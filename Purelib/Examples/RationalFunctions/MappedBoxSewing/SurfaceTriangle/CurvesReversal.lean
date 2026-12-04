module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.CurvesFour
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.CurvesAcceleration

import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeGeodesic

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Side
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Relative
import Purelib.RationalFunctions.Curve.Differential

import Purelib.RationalFunctions.Curve.Scale
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Gaussian.Cast
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Geodesic
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Integration.Program.Comparison
import Purelib.Polynomial.Bounds.Horner
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Integration.Program.Gaussian.Admission.Reversal
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Integration.Program.Gaussian.Reversal
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Plane.Point.RationalMap.Composition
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

namespace Jacobian.Boundary.SurfaceReference.Triangle.Curves.Reversal

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Jacobian.Boundary.PhysicalSources

/-- The genuine descending unit parameter retains its two original finite polynomial coefficients. -/
private def parameter : DensePolynomial Canonical := ⟨[-1, 1]⟩

/-- The finite parameter polynomial reads the complementary original rational time. -/
private theorem parameter_value (time : Rational) :
    parameter.eval (Cast.Path.ofCoordinate time) =
      Cast.Path.ofCoordinate (1 - time) := by
  change ((0 : Canonical) * ⟨time, 0⟩ + (-1)) * ⟨time, 0⟩ + 1 = ⟨1 - time, 0⟩
  apply Canonical.ext <;> dsimp only [Canonical.mul_re, Canonical.mul_im, Canonical.add_re,
    Canonical.add_im, Canonical.neg_re, Canonical.neg_im,
      Canonical.zero_re, Canonical.zero_im, Canonical.one_re, Canonical.one_im] <;> ring1

/-- Formal differentiation of that same finite parameter table gives signed speed minus one. -/
private theorem parameter_tangent (time : Rational) :
    (Derivative.derivative parameter).eval
      (Cast.Path.ofCoordinate time) = (-1 : Canonical) := by
  change (0 : Canonical) * ⟨time, 0⟩ + (-1) = -1
  apply Canonical.ext <;> dsimp only [Canonical.mul_re, Canonical.mul_im, Canonical.add_re,
    Canonical.add_im, Canonical.neg_re, Canonical.neg_im,
      Canonical.zero_re, Canonical.zero_im, Canonical.one_re, Canonical.one_im] <;> ring1

/-- Differentiating the same signed speed table gives the true zero speed derivative. -/
private theorem parameter_acceleration (time : Rational) :
    (Derivative.derivative
      (Derivative.derivative parameter)).eval
        (Cast.Path.ofCoordinate time) = (0 : Canonical) := by
  rfl

/-- Retain the four actual original mapped position curves under the same descending parameter. -/
private def curves : VectorData RationalCurve 4 := vectorOfFn fun side =>
  (Four.curves.get side).curve.precompose parameter

/-- Each complete reversed position curve retains the original numerator, denominator and parameter tables. -/
private theorem curve_original (side : Fin 4) : curves.get side =
    (Four.curves.get side).curve.precompose parameter := vectorOfFn_apply _ side

/-- The exact field type keeps each missing first derivative indexed by its original reversed position curve. -/
private def First (side : Fin 4) : Type := (curves.get side).Differential

/-- Materialize only the four missing reversed-position first derivative caches once. -/
private def firsts : DependentVector First := .ofFn fun side => RationalCurve.Differential.ofCurve (curves.get side)

/-- Each missing first derivative retains its complete original factory expression. -/
private theorem first_original (side : Fin 4) : firsts.get side =
    RationalCurve.Differential.ofCurve (curves.get side) := DependentVector.ofFn_get _ side

/-- Retain each genuine reversed-position tangent table outside all source and request callbacks. -/
private def velocities : VectorData RationalCurve 4 := vectorOfFn fun side => (firsts.get side).tangentCurve

/-- The saved velocity table is the original reversed-position quotient derivative. -/
private theorem velocity_original (side : Fin 4) : velocities.get side =
    (firsts.get side).tangentCurve := vectorOfFn_apply _ side

/-- The exact acceleration field retains the same reversed tangent-curve owner. -/
private def Second (side : Fin 4) : Type := (velocities.get side).Differential

/-- Materialize only the missing reversed tangent-curve derivative caches once. -/
private def seconds : DependentVector Second :=
  .ofFn fun side => RationalCurve.Differential.ofCurve (velocities.get side)

/-- The complete reversed acceleration cache retains its exact original factory. -/
private theorem second_original (side : Fin 4) : seconds.get side =
    RationalCurve.Differential.ofCurve (velocities.get side) := DependentVector.ofFn_get _ side

/-- Pure rational-map domains retain the actual reversed position denominator at every original finite probe. -/
private theorem defined (side : Fin 4) (time : Rational) : (curves.get side).denominatorAt time ≠ 0 := by
  rewrite [curve_original]
  exact (Four.curves.get side).curve.denominatorAt_precompose_ne parameter time (1 - time)
    (parameter_value time) (Four.defined side (1 - time))

/-- The saved reversed position reads the same original image at the complementary parameter. -/
private theorem point (side : Fin 4) (time : Rational) :
    (curves.get side).point time = (Four.curves.get side).curve.point (1 - time) := by
  rewrite [curve_original]
  exact (Four.curves.get side).curve.point_precompose parameter time (1 - time) (parameter_value time)

/-- The original formal composition derivative gives the actual signed reversed velocity. -/
private theorem tangent (side : Fin 4) (time : Rational) :
    (firsts.get side).tangent time = (Four.differentials.get side).tangent (1 - time) * (-1 : Canonical) := by
  have actual := (Four.differentials.get side).tangent_precompose parameter
    ((firsts.get side).cast (curve_original side)) time (1 - time) (parameter_value time)
    (Four.defined side (1 - time))
  rewrite [parameter_tangent] at actual
  exact ((firsts.get side).cast_tangent (curve_original side) time).symm.trans actual

/-- The original nonzero physical scan and signed unit speed exclude zero on the same reversed interval. -/
private theorem nonzero (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (firsts.get side).tangent time ≠ 0 := by
  rewrite [tangent]
  have mappedLower := Fraction.Order.Arithmetic.sub_nonneg_direct upper
  have mappedUpper : 1 - time ≤ 1 :=
    (Fraction.Order.Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
  exact Purelib.Data.Gaussian.Field.mul_ne_zero_direct
    (Acceleration.nonzero side (1 - time) mappedLower mappedUpper) (by decide)

/-- The reversed initial endpoint is the same original terminal position, without any new phase normalization. -/
private theorem initial_original (side : Fin 4) :
    (curves.get side).point 0 = (Four.curves.get side).curve.point 1 :=
  (point side 0).trans (congrArg (Four.curves.get side).curve.point (by ring1))

/-- The reversed terminal endpoint is the same original initial position in its actual original chart. -/
private theorem terminal_original (side : Fin 4) :
    (curves.get side).point 1 = (Four.curves.get side).curve.point 0 :=
  (point side 1).trans (congrArg (Four.curves.get side).curve.point (by ring1))

/-- The original affine velocity owner supplies an exact polynomial reference for the reversed tangent table. -/
private def Reference (side : Fin 4) : RationalCurve :=
  ((Side.curves.get side).precompose parameter).scale (-1)

/-- Both actual reversed tangent and retained affine reference have their original denominator exclusions. -/
private theorem velocity_defined (side : Fin 4) (time : Rational) :
    (velocities.get side).denominatorAt time ≠ 0 := by
  rewrite [velocity_original]
  exact (firsts.get side).tangentCurve_defined time (defined side time)

/-- The reference retains the old whole affine velocity curve's actual denominator at every finite probe. -/
private theorem reference_defined (side : Fin 4) (time : Rational) : (Reference side).denominatorAt time ≠ 0 :=
  ((Side.curves.get side).precompose parameter).scale_defined (-1) time
    ((Side.curves.get side).denominatorAt_precompose_ne parameter time (1 - time)
      (parameter_value time) (Acceleration.old_defined side (1 - time)))

/-- Genuine whole composition and scale readbacks agree with the actual reversed position tangent. -/
private theorem reference_point (side : Fin 4) (time : Rational) :
    (Reference side).point time = (velocities.get side).point time := by
  rewrite [Reference, RationalCurve.scale_point,
    (Side.curves.get side).point_precompose parameter time (1 - time) (parameter_value time),
    Acceleration.points, Acceleration.velocity_original,
    (Four.differentials.get side).tangentCurve_point, velocity_original,
    (firsts.get side).tangentCurve_point, tangent]
  apply Canonical.ext <;> dsimp only [Canonical.mul_re, Canonical.mul_im, Canonical.neg_re, Canonical.neg_im,
      Canonical.zero_re, Canonical.zero_im, Canonical.one_re, Canonical.one_im] <;> ring1

/-- The finite original coefficient-count probes derive the true reversed second jet from formal polynomial laws. -/
private theorem acceleration (side : Fin 4) (time : Rational) :
    (seconds.get side).tangent time = (Acceleration.derivatives.get side).tangent (1 - time) := by
  let intermediate := RationalCurve.Differential.ofCurve ((Side.curves.get side).precompose parameter)
  let reference := RationalCurve.Differential.ofCurve (Reference side)
  have samples : RationalCurve.Differential.ProbeAgreement (velocities.get side) (Reference side) := by
    intro index
    exact ⟨velocity_defined side (index.val : Rational), reference_defined side (index.val : Rational),
      reference_point side (index.val : Rational)⟩
  have same := RationalCurve.Differential.tangent_eq_of_probes (seconds.get side) reference samples time
    (velocity_defined side time) (reference_defined side time)
  have scaled := intermediate.tangent_scale (-1) reference time
  have composed := (Side.preparations.get side).differential.tangent_precompose parameter intermediate
    time (1 - time) (parameter_value time) (Acceleration.old_defined side (1 - time))
  rewrite [parameter_tangent] at composed
  refine same.symm.trans (scaled.trans ((congrArg (fun value : Canonical => (-1 : Canonical) * value)
    composed).trans ?_))
  have old := Acceleration.derivative_eq side (1 - time)
  rewrite [old]
  apply Canonical.ext <;> dsimp only [Canonical.mul_re, Canonical.mul_im, Canonical.neg_re, Canonical.neg_im,
      Canonical.zero_re, Canonical.zero_im, Canonical.one_re, Canonical.one_im] <;> ring1

/-- Read genuine intrinsic curvature on the retained descending position, velocity and acceleration caches. -/
private def coefficient (side : Fin 4) (time : Rational) : Canonical :=
  ⟨Connection.Geodesic.expressionValue flatFactor.factorization flatConnection
    ⟨((curves.get side).point time).re, ((curves.get side).point time).im⟩
    ⟨((firsts.get side).tangent time).re, ((firsts.get side).tangent time).im⟩
    ⟨((firsts.get side).tangent time).re, ((firsts.get side).tangent time).im⟩
    ⟨((seconds.get side).tangent time).re, ((seconds.get side).tangent time).im⟩, 0⟩

/-- The intrinsic simultaneous scaling law cancels the actual zero speed derivative on abstract scalar readings. -/
private theorem negative_value (point velocity acceleration : Canonical) :
    Connection.Geodesic.expressionValue flatFactor.factorization flatConnection ⟨point.re, point.im⟩
        ⟨(velocity * (-1 : Canonical)).re, (velocity * (-1 : Canonical)).im⟩
        ⟨(velocity * (-1 : Canonical)).re, (velocity * (-1 : Canonical)).im⟩
        ⟨acceleration.re, acceleration.im⟩ =
      -Connection.Geodesic.expressionValue flatFactor.factorization flatConnection ⟨point.re, point.im⟩
        ⟨velocity.re, velocity.im⟩ ⟨velocity.re, velocity.im⟩ ⟨acceleration.re, acceleration.im⟩ := by
  have actual := Connection.Geodesic.expressionValue_reparameterization flatFactor.factorization flatConnection
    ⟨point.re, point.im⟩ ⟨velocity.re, velocity.im⟩ ⟨acceleration.re, acceleration.im⟩
    (-1) 0 (by decide)
  have first : (⟨(velocity * (-1 : Canonical)).re, (velocity * (-1 : Canonical)).im⟩ : Point Rational) =
      ⟨(-1 : Rational) * velocity.re, (-1 : Rational) * velocity.im⟩ := by
    apply Point.ext <;> dsimp only [Canonical.mul_re, Canonical.mul_im, Canonical.neg_re, Canonical.neg_im,
      Canonical.one_re, Canonical.one_im] <;> ring1
  have second : (⟨acceleration.re, acceleration.im⟩ : Point Rational) =
      ⟨(-1 : Rational) * (-1) * acceleration.re + 0 * velocity.re,
        (-1 : Rational) * (-1) * acceleration.im + 0 * velocity.im⟩ := by
    apply Point.ext <;> ring1
  exact (congrArg (fun value : Point Rational =>
    Connection.Geodesic.expressionValue flatFactor.factorization flatConnection ⟨point.re, point.im⟩
      value value ⟨acceleration.re, acceleration.im⟩) first).trans
    ((congrArg (fun value : Point Rational =>
      Connection.Geodesic.expressionValue flatFactor.factorization flatConnection ⟨point.re, point.im⟩
        ⟨(-1 : Rational) * velocity.re, (-1 : Rational) * velocity.im⟩
        ⟨(-1 : Rational) * velocity.re, (-1 : Rational) * velocity.im⟩ value) second).trans
      (actual.trans (by ring1)))

/-- The true descending first and second jets derive the original signed geodesic source coefficient. -/
private theorem coefficient_reversed (side : Fin 4) (time : Rational) :
    coefficient side time = -Acceleration.coefficient side (1 - time) := by
  have accelerationReading := congrArg (fun value : Canonical =>
    Connection.Geodesic.expressionValue flatFactor.factorization flatConnection
      ⟨((curves.get side).point time).re, ((curves.get side).point time).im⟩
      ⟨((firsts.get side).tangent time).re, ((firsts.get side).tangent time).im⟩
      ⟨((firsts.get side).tangent time).re, ((firsts.get side).tangent time).im⟩
      ⟨value.re, value.im⟩) (acceleration side time)
  have velocityReading := congrArg (fun value : Canonical =>
    Connection.Geodesic.expressionValue flatFactor.factorization flatConnection
      ⟨((curves.get side).point time).re, ((curves.get side).point time).im⟩
      ⟨value.re, value.im⟩ ⟨value.re, value.im⟩
      ⟨((Acceleration.derivatives.get side).tangent (1 - time)).re,
        ((Acceleration.derivatives.get side).tangent (1 - time)).im⟩) (tangent side time)
  have pointReading := congrArg (fun value : Canonical =>
    Connection.Geodesic.expressionValue flatFactor.factorization flatConnection ⟨value.re, value.im⟩
      ⟨(((Four.differentials.get side).tangent (1 - time)) * (-1 : Canonical)).re,
        (((Four.differentials.get side).tangent (1 - time)) * (-1 : Canonical)).im⟩
      ⟨(((Four.differentials.get side).tangent (1 - time)) * (-1 : Canonical)).re,
        (((Four.differentials.get side).tangent (1 - time)) * (-1 : Canonical)).im⟩
      ⟨((Acceleration.derivatives.get side).tangent (1 - time)).re,
        ((Acceleration.derivatives.get side).tangent (1 - time)).im⟩) (point side time)
  apply Canonical.ext
  · exact accelerationReading.trans (velocityReading.trans (pointReading.trans
      (negative_value ((Four.curves.get side).curve.point (1 - time))
        ((Four.differentials.get side).tangent (1 - time))
        ((Acceleration.derivatives.get side).tangent (1 - time)))))
  · change (0 : Rational) = -0
    ring1

/-- Retain only the four genuinely missing reversed programmes at their original physical programme indices. -/
private def programs : VectorData RefinementProgram 4 := vectorOfFn fun side =>
  (PhysicalSources.source false side).program.reverseParameter

/-- Every descending programme is the exact signed reversal of its own old physical programme. -/
private theorem program_original (side : Fin 4) : programs.get side =
    (PhysicalSources.source false side).program.reverseParameter := vectorOfFn_apply _ side

/-- Genuine formal jets and the old physical admission supply the reversed intrinsic-geodesic admission. -/
private theorem admitted (side : Fin 4) : (programs.get side).Admits (coefficient side) := by
  rewrite [program_original]
  exact (Acceleration.admitted side).reverseParameter.congr fun time _ _ => (coefficient_reversed side time).symm

/-- Complete reversed observations retain their exact independently indexed original programmes. -/
private def Observations : Type 2 := DependentVector fun side : Fin 4 => (programs.get side).Observation

/-- Adopt a supplied whole reversed observation bank before constructing any genuinely missing entry. -/
private def prepare (supplied : Option Observations) : Observations :=
  match supplied with
  | some saved => saved
  | none => .ofFn fun side => RefinementProgram.Observation.prepare (programs.get side)

/-- The supplied complete reversed observation bank is returned verbatim. -/
private theorem prepare_some (saved : Observations) : prepare (some saved) = saved := by rfl

/-- Only the absent-bank branch constructs the four missing same-programme observations once. -/
private theorem prepare_none : prepare none =
    DependentVector.ofFn (fun side => RefinementProgram.Observation.prepare (programs.get side)) := by rfl

/-- The absent-bank constructor computes exactly its own programme's missing completed observation. -/
private theorem prepare_none_get (side : Fin 4) : (prepare none).get side =
    RefinementProgram.Observation.prepare (programs.get side) :=
  (congrArg (fun saved : Observations => saved.get side) prepare_none).trans (DependentVector.ofFn_get _ side)

/-- Each retained paid cancellation uses the old physical observation and its own saved reversed observation. -/
private def Cancellation (saved : Observations) (side : Fin 4) : Type :=
  NamedEquivalent (CoherentNamed.add (Relative.physicalObservations.get side).output (saved.get side).output).name
    (CoherentNamed.Coherence.exact 0).name

/-- Actual reversed coefficients cancel the two original heads through their same saved comparison controllers. -/
private def cancelAt (saved : Observations) (side : Fin 4) : Cancellation saved side :=
  (Acceleration.admitted side).reverse_output_zero_ofHeadComparisons (admitted side)
    (fun time _ _ => coefficient_reversed side time)
    (Relative.physicalObservations.get side).output (saved.get side).output
    (Relative.physicalObservations.get side).geometric (saved.get side).geometric
    (Relative.physicalObservations.get side).output_original (saved.get side).output_original
    (Relative.physicalObservations.get side).geometric_original (saved.get side).geometric_original
    (Relative.physicalObservations.get side).comparison (saved.get side).comparison
    (Relative.physicalObservations.get side).comparison_original (saved.get side).comparison_original

/-- The full cancellation factory consumes both saved observations and their original ordered comparison factors. -/
private theorem cancelAt_original (saved : Observations) (side : Fin 4) : cancelAt saved side =
    (Acceleration.admitted side).reverse_output_zero_ofHeadComparisons (admitted side)
      (fun time _ _ => coefficient_reversed side time)
      (Relative.physicalObservations.get side).output (saved.get side).output
      (Relative.physicalObservations.get side).geometric (saved.get side).geometric
      (Relative.physicalObservations.get side).output_original (saved.get side).output_original
      (Relative.physicalObservations.get side).geometric_original (saved.get side).geometric_original
      (Relative.physicalObservations.get side).comparison (saved.get side).comparison
      (Relative.physicalObservations.get side).comparison_original (saved.get side).comparison_original := by rfl

/-- Retain the four genuine local source cancellations in the same original boundary occurrence order. -/
private def cancellations (saved : Observations) : DependentVector (Cancellation saved) := .ofFn (cancelAt saved)

/-- Each complete paid factor retains its original admission, old observation, new observation and both controllers. -/
private theorem cancellation_original (saved : Observations) (side : Fin 4) :
    (cancellations saved).get side = cancelAt saved side := DependentVector.ofFn_get _ side

/-- The forward geodesic observation remains the same complete original physical observation tuple. -/
private theorem forward_original (side : Fin 4) : (Relative.Geodesic.comparisons.get side).1 =
    Relative.physicalObservations.get side := Relative.Geodesic.comparison_observation side


end Jacobian.Boundary.SurfaceReference.Triangle.Curves.Reversal

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
