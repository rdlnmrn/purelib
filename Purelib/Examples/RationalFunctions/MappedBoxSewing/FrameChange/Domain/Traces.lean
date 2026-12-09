module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base

public import Purelib.RationalFunctions.Curve.Turning
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled
public import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange
public import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
public import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.RationalFunctions.Multivariate.Identity
import Purelib.RationalFunctions.Curve.Canonical.Circle.Inverse
public import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.RationalFunctions.Curve.Turning.Map
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Geometry.Plane.Point.RationalMap
public import Purelib.Polynomial.Multivariate.Sparse
public import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Gaussian.Basic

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
namespace Traces
/-- Read the original physical frame-coordinate cache once before constructing its four side traces. -/
@[expose] public def coordinates := physicalChange.coordinates
/-- Read the original two physical frame-form caches once before their four genuine curve compositions. -/
@[expose] public def forms := physicalChange.forms
/-- Construct each actual original frame trace over its same retained ordered physical side preparation.
The shared chart and frame coefficients remain the original physical
change. Each entry retains its own source composition, first derivatives,
quotient output preparation and scalar contraction; no endpoint-selected
arc or new physical program replaces the original four occurrences.
-/
@[expose] public def retained : DependentVector (fun side =>
    Scaled.FrameChange.Trace physicalChange (sourcePreparations.get side)) :=
  .ofFn fun side => Scaled.FrameChange.Trace.ofFrameCaches physicalChange (sourcePreparations.get side)
    coordinates rfl forms rfl
/-- Every retained trace has exactly the original same-side frame-cache constructor provenance. -/
private theorem retained_original (side : Fin 4) : retained.get side =
    Scaled.FrameChange.Trace.ofFrameCaches physicalChange (sourcePreparations.get side)
      coordinates rfl forms rfl :=
  DependentVector.ofFn_get _ side
/-- This constructor prepares the very same horizontal quotient as its output curve. -/
public theorem output_curve_original (side : Fin 4) :
    (retained.get side).output.outputCurve = (retained.get side).output.horizontal.curve := by
  rewrite [retained_original]
  rfl
/-- Each actual trace source is the same original physical side's quotient map. -/
private theorem source_original (side : Fin 4) :
    (retained.get side).coordinate.source = (sourcePreparations.get side).rationalMap 0 := by
  rewrite [retained_original]
  exact Scaled.FrameChange.Trace.ofFrameCaches_source _ _ _ _ _ _
/-- The actual retained frame coordinate has its genuine finite polynomial real table. -/
public theorem real_identity : physicalChange.coordinates.x.Identity
    (RationalFunction.ofPolynomial (Sparse.sub (Sparse.constant 1) (Sparse.pow (Sparse.atom 1) 2))) := by
  decide
/-- The same original coordinate bank has its genuine finite polynomial imaginary table. -/
public theorem imaginary_identity : physicalChange.coordinates.y.Identity
    (RationalFunction.ofPolynomial (Sparse.mul (Sparse.constant 2) (Sparse.atom 1))) := by
  decide
/-- Original coordinate identities and actual admitted domains give the full retained frame point along each side. -/
public theorem coordinate_value (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    physicalChange.coordinates.eval ((sourcePreparations.get side).chartPoint time) =
      (⟨1 - ((sourcePoints time).get side).y ^ 2, 2 * ((sourcePoints time).get side).y⟩ : Point Rational) := by
  have domain := physicalChange.coordinates_defined (factor := flatFactor) (unitMapData side time lower upper)
    (unitTargetAdmitted side time lower upper)
  apply Point.ext
  · have same := real_identity.eval (Point.environment ((sourcePreparations.get side).chartPoint time))
      domain.1 (RationalFunction.defined_ofPolynomial _ _)
    change physicalChange.coordinates.x.eval _ = _
    rewrite [same, RationalFunction.eval_ofPolynomial, Sparse.eval_sub, Sparse.eval_constant,
      Sparse.eval_pow, Sparse.eval_atom, source_point]
    rfl
  · have same := imaginary_identity.eval (Point.environment ((sourcePreparations.get side).chartPoint time))
      domain.2 (RationalFunction.defined_ofPolynomial _ _)
    change physicalChange.coordinates.y.eval _ = _
    rewrite [same, RationalFunction.eval_ofPolynomial, Sparse.eval_mul, Sparse.eval_constant,
      Sparse.eval_atom, source_point]
    rfl
/-- The original map and target-metric domains define every actual composed frame curve on the whole side. -/
public theorem defined (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (retained.get side).output.horizontal.curve.denominatorAt time ≠ 0 :=
  (retained.get side).output.horizontal.defined time
    ((retained.get side).coordinates_defined time (source_defined side time lower upper)
      (physicalChange.coordinates_defined (factor := flatFactor) (unitMapData side time lower upper)
        (unitTargetAdmitted side time lower upper)))
/-- Every actual side trace reads the same physical frame coordinates at the original prepared source point. -/
private theorem point (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (retained.get side).output.horizontal.curve.point time =
      (⟨(physicalChange.coordinates.eval ((sourcePreparations.get side).chartPoint time)).x,
        (physicalChange.coordinates.eval ((sourcePreparations.get side).chartPoint time)).y⟩ : Canonical) := by
  have frameDefined := physicalChange.coordinates_defined (factor := flatFactor)
    (unitMapData side time lower upper) (unitTargetAdmitted side time lower upper)
  have sourceDefined := source_defined side time lower upper
  have actual := (retained.get side).output.horizontal.point time
    ((retained.get side).coordinates_defined time sourceDefined frameDefined)
  rewrite [(retained.get side).coordinates_eval time sourceDefined frameDefined] at actual
  exact actual
/-- The retained quotient frame curve reads its actual whole-time radial-circle polynomial coordinates. -/
public theorem point_value (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (retained.get side).output.horizontal.curve.point time =
      (⟨1 - ((sourcePoints time).get side).y ^ 2, 2 * ((sourcePoints time).get side).y⟩ : Canonical) := by
  rewrite [point side time lower upper, coordinate_value side time lower upper]
  rfl
/-- The same original stereographic denominator is strictly positive throughout every side occurrence. -/
public theorem axis_scale_positive (side : Fin 4) (time : Rational) :
    0 < ((sourcePoints time).get side).y ^ 2 + 1 :=
  (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1)
    (Arithmetic.sq_nonneg_direct ((sourcePoints time).get side).y)).trans_eq (by ring1)
/-- The complete retained frame trace is the parent's actual moving axis with its true positive radial scale.
This is a same-parameter equality on the whole original side, using the
actual physical ordinate in either retained mapped cell. It identifies
full curve geometry, without choosing an endpoint interpolation or
asserting a source-period, seam-word or scanner comparison.
-/
private theorem moving_axis (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (⟨((retained.get side).output.horizontal.curve.point time).re,
      ((retained.get side).output.horizontal.curve.point time).im⟩ : Point Rational) =
      Point.Vector.scale (((sourcePoints time).get side).y ^ 2 + 1)
        (movingAxis (⟨(((curves.get cell).get side).point time).re,
          (((curves.get cell).get side).point time).im⟩ : Point Rational)) := by
  rewrite [point_value side time lower upper]
  have products := Circle.circle_one_coordinate_products ((sourcePoints time).get side).y
  apply Point.ext
  · change 1 - ((sourcePoints time).get side).y ^ 2 = _ *
      ((Circle.circle 1).point (((curves.get cell).get side).point time).im).re
    rewrite [side_ordinate cell side time lower upper]
    exact products.1.symm.trans (by ring1)
  · change 2 * ((sourcePoints time).get side).y = _ *
      ((Circle.circle 1).point (((curves.get cell).get side).point time).im).im
    rewrite [side_ordinate cell side time lower upper]
    exact products.2.symm.trans (by ring1)
/-- The genuine original admitted Jacobian and target frame exclude zero throughout each retained side trace. -/
public theorem nonzero (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (retained.get side).output.outputPrepared.position 1 time ≠ 0 :=
  (retained.get side).nonzero (factor := flatFactor) time (source_defined side time lower upper)
    (unitMapData side time lower upper) (unitFrame side time lower upper)
/-- The original angular program already admits this exact physical frame-form contraction. -/
public theorem form_admitted (side : Fin 4) : (angularPrograms.get side).Admits
    (fun time => (⟨physicalChange.alongCurve (sourcePreparations.get side) time, 0⟩ : Canonical)) := by
  apply (unit_correction_admitted side).congr
  intro time _ _
  apply Canonical.ext
  · change 1 * _ = _
    exact Fraction.Field.one_mul _
  · rfl
/-- Each unchanged original angular program genuinely admits its same retained trace's complete turning coefficient.
The original four source admissions and admitted map/frame caches derive
this meaning. Program models, errors, chronological controllers, saved
heads and the whole zero/removal branch remain unchanged.
-/
public theorem turning_admitted (side : Fin 4) : (angularPrograms.get side).Admits
    ((retained.get side).output.outputPrepared.turningCoefficient 1) :=
  (retained.get side).turning_admitted_of_form (factor := flatFactor)
    (fun time inside => source_defined side time inside.1 inside.2)
    (fun time inside => unitMapData side time inside.1 inside.2)
    (fun time inside => unitFrame side time inside.1 inside.2)
    (angularPrograms.get side) (form_admitted side)
/-- The actual right-side trace starts on the original positive real ray. -/
private theorem initial : (retained.get 1).output.horizontal.curve.point 0 = (⟨1, 0⟩ : Canonical) := by
  rewrite [point_value 1 0 (by decide) (by decide)]
  decide
/-- The same actual right-side trace finishes on the original positive imaginary ray. -/
private theorem terminal : (retained.get 1).output.horizontal.curve.point 1 = (⟨0, 2⟩ : Canonical) := by
  rewrite [point_value 1 1 (by decide) (by decide)]
  decide
/-- The retained physical correction trace has genuinely distinct endpoints, independently of any scanner or period. -/
public theorem endpoints_distinct :
    (retained.get 1).output.horizontal.curve.point 0 ≠ (retained.get 1).output.horizontal.curve.point 1 := by
  rewrite [initial, terminal]
  decide
/-- Each physically admitted trace program keeps its independently retained original angular observation. -/
private theorem head_original (side : Fin 4) : angularObservations.get side = (angularPrograms.get side).output :=
  angular_observation_original side
end Traces

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
