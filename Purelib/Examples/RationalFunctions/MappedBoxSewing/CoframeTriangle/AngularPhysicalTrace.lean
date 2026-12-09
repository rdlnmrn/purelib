module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularDiagonalSources

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources.Curvature

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Relative

import Purelib.RationalFunctions.Curve.Turning
public import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Geometry.Rational.Plane.Turn.Differential
public import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
public import Purelib.Integration.Program.Gaussian.Admission.Reversal
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Gaussian.Basic
public import Purelib.Approximation.Gaussian.Equivalence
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

namespace Coframe.Triangle.Angular.Physical.Trace

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Jacobian.Boundary

/-- The increasing actual Trace keeps its original whole quotient preparation and polynomial edge. -/
public abbrev firstPrepared := (Traces.retained.get 1).output.outputPrepared

/-- Its original polynomial edge remains independent of every physical/coframe scan owner. -/
public abbrev firstEdge := firstPrepared.edge

/-- The original actual first-jet cache is selected without differentiating the retained Trace again. -/
public abbrev firstPartials := (Traces.retained.get 1).output.edgePartials

/-- The retained Trace jet bank is exactly the formal derivative bank of its original polynomial edge. -/
private theorem first_partials_original : firstPartials = firstEdge.derivatives :=
  (Traces.retained.get 1).output.edgePartials_eq

/-- The original increasing Trace reads its genuine whole stereographic-coordinate polynomial on the unit interval. -/
private theorem first_value (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.value firstEdge 1 time = (⟨1 - time ^ 2, 2 * time⟩ : Pair Rational 1) :=
  (PhysicalSources.Relative.frame_scan_value 1 time lower upper).trans
    (congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Pair Rational 1))
      (Traces.point_value 1 time lower upper))

/-- The same original whole Trace domain supplies actual interval-wide zero exclusion. -/
private theorem first_nonzero (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.value firstEdge 1 time ≠ 0 := by
  rewrite [PhysicalSources.Relative.frame_scan_value 1 time lower upper]
  exact Traces.nonzero 1 time lower upper

/-- The actual decreasing Trace is the same retained increasing path under its true one-minus-time parameter map. -/
private theorem reflected (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.turning DiagonalSources.phaseEdge DiagonalSources.phasePartials 1 time =
      -Path.turning firstEdge firstPartials 1 (1 - time) := by
  have after := Arithmetic.sub_nonneg_direct upper
  have before : 1 - time ≤ (1 : Rational) :=
    (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
  have cross (amount : Rational) (lower : 0 < amount) (upper : amount < 1) :
      Pair.scale ((DensePolynomial.constant (1 : Rational)).eval amount)
          (Path.value DiagonalSources.phaseEdge 1 amount) =
        Pair.scale ((DensePolynomial.constant (1 : Rational)).eval amount)
          (Path.value firstEdge 1 (1 + -1 * amount)) := by
    have lo := Arithmetic.le_of_lt_direct lower
    have hi := Arithmetic.le_of_lt_direct upper
    have reverseLo := Arithmetic.sub_nonneg_direct hi
    have reverseHi : 1 - amount ≤ (1 : Rational) :=
      (Arithmetic.sub_le_sub_left_direct lo 1).trans_eq (by ring1)
    apply congrArg (Pair.scale ((DensePolynomial.constant (1 : Rational)).eval amount))
    rewrite [show (1 : Rational) + -1 * amount = 1 - amount by ring1]
    exact (DiagonalSources.phase_value amount lo hi).trans (first_value (1 - amount) reverseLo reverseHi).symm
  have sourceNonzero : Path.value firstEdge 1 (1 + -1 * time) ≠ 0 := by
    rewrite [show (1 : Rational) + -1 * time = 1 - time by ring1]
    exact first_nonzero (1 - time) after before
  have actual := Path.turning_affine_of_cross_scaled_values firstEdge DiagonalSources.phaseEdge
    (DensePolynomial.constant 1) (DensePolynomial.constant 1) firstPartials DiagonalSources.phasePartials
    first_partials_original DiagonalSources.phase_partials_original 1 (by decide)
    1 (-1) 0 1 (by decide) cross time sourceNonzero (DiagonalSources.phase_nonzero time lower upper)
    (by rewrite [DensePolynomial.eval_constant]; decide) (by rewrite [DensePolynomial.eval_constant]; decide)
  rewrite [show (1 : Rational) + -1 * time = 1 - time by ring1] at actual
  exact actual.trans (by ring1)

/-- Adopt the original increasing Trace programme and its actual completed whole Observation. -/
public abbrev firstObservation := PhysicalSources.Relative.frameObservations.get 1

/-- The same original increasing Trace programme has its genuine original polynomial first-jet admission. -/
public theorem first_admitted : (angularPrograms.get 1).Admits
    (fun time => (⟨Path.turning firstEdge firstPartials 1 time, 0⟩ : Canonical)) := by
  apply (Traces.turning_admitted 1).congr
  intro time lower upper
  have actual := firstPrepared.edge_turning_parameter (by decide : (0 : Rational) < 1)
    firstPartials first_partials_original time (Traces.defined 1 time lower upper)
    (Traces.nonzero 1 time lower upper)
  exact (firstPrepared.turningCoefficient_unit 1 time).trans
    (congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical)) actual.symm)

/-- The same two genuine original angular coefficients have their actual signed one-minus-time relation. -/
public theorem coefficient (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (⟨Path.turning DiagonalSources.phaseEdge DiagonalSources.phasePartials 1 time, 0⟩ : Canonical) =
      -(⟨Path.turning firstEdge firstPartials 1 (1 - time), 0⟩ : Canonical) := by
  apply Basic.ext
  · exact reflected time lower upper
  · change (0 : Rational) = -0
    ring1

/-- True signed reverse substitution pays the two same retained Trace source heads with both original controllers. -/
@[expose] public def cancellation : NamedEquivalent
    (CoherentNamed.add firstObservation.output DiagonalSources.phaseObservation.output).name
    (CoherentNamed.Coherence.exact 0).name :=
  first_admitted.reverse_output_zero_ofHeadComparisons DiagonalSources.phase_admitted
    coefficient
    firstObservation.output DiagonalSources.phaseObservation.output
    firstObservation.geometric DiagonalSources.phaseObservation.geometric
    firstObservation.output_original DiagonalSources.phaseObservation.output_original
    firstObservation.geometric_original DiagonalSources.phaseObservation.geometric_original
    firstObservation.comparison DiagonalSources.phaseObservation.comparison
    firstObservation.comparison_original DiagonalSources.phaseObservation.comparison_original

/-- The complete paid reversal factory retains both original sources, all saved fields and true coefficient relation. -/
private theorem cancellation_original : cancellation =
    first_admitted.reverse_output_zero_ofHeadComparisons DiagonalSources.phase_admitted coefficient
      firstObservation.output DiagonalSources.phaseObservation.output
      firstObservation.geometric DiagonalSources.phaseObservation.geometric
      firstObservation.output_original DiagonalSources.phaseObservation.output_original
      firstObservation.geometric_original DiagonalSources.phaseObservation.geometric_original
      firstObservation.comparison DiagonalSources.phaseObservation.comparison
      firstObservation.comparison_original DiagonalSources.phaseObservation.comparison_original := by rfl

/-- Both original complete observations retain their actual source and chronological controller owners. -/
private def retained :=
  (firstObservation, firstObservation.comparison, DiagonalSources.phaseObservation,
    DiagonalSources.phaseObservation.comparison)

/-- The Trace cancellation keeps both original source observations with their exact original programme indices. -/
private theorem retained_original : retained =
    (PhysicalSources.Relative.frameObservations.get 1, (PhysicalSources.Relative.frameObservations.get 1).comparison,
      PhysicalSources.Relative.frameObservations.get 3,
        (PhysicalSources.Relative.frameObservations.get 3).comparison) :=
  by rfl

end Coframe.Triangle.Angular.Physical.Trace

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
