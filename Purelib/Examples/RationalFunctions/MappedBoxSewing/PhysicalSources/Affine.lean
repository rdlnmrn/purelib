module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchorsSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Corner
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core

import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
public import Purelib.RationalFunctions.Curve.Turning
import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
public import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.Rat.Interval.Basic
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
public import Purelib.RationalFunctions.Curve.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Polynomial.Bounds.Horner
public import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.RationalFunctions.Curve.Turning.Map
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Geometry.Plane.Point.Vector.Matrix
public import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
public import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
public import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Multivariate.Evaluation
public import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
public import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
public import Purelib.Data.Gaussian.Basic
public import Purelib.Polynomial.Dense.Basic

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
namespace Jacobian.Boundary.PhysicalSources
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Rational
open Traces.Sources.Chords.Anchors
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
namespace Affine

/-- Retain the actual two Jacobian rays at each same physical corner vertex. -/
@[expose] public def endpointsAt (side : Fin 4) : Canonical × Canonical :=
  let matrix := Matrix.RationalFunctions.eval
    (Point.environment ((sourcePreparations.get side).chartPoint 1)) slopeExpressions.jacobian
  let first := Point.Vector.transform matrix (sourceVelocities.get side)
  let last := Point.Vector.transform matrix (sourceVelocities.get (Traces.Sources.Chords.Anchors.Sewing.following side))
  (⟨first.x, first.y⟩, ⟨last.x, last.y⟩)
/-- Cache each actual corner's endpoint pair once. -/
@[expose] public def endpoints : VectorData (Canonical × Canonical) 4 := vectorOfFn endpointsAt
/-- Read the actual retained physical corner endpoint pair. -/
public theorem endpoints_original (side : Fin 4) : endpoints.get side = endpointsAt side := vectorOfFn_apply _ side
/-- Construct the missing actual rational line curves from the retained physical Jacobian endpoints. -/
@[expose] public def curves : VectorData Purelib.RationalFunctions.Curve.RationalCurve 4 :=
  vectorOfFn fun side => Line.segment (endpoints.get side).1 (endpoints.get side).2
/-- Read each actual line curve's original endpoint constructor. -/
public theorem curve_original (side : Fin 4) : curves.get side =
    Line.segment (endpoints.get side).1 (endpoints.get side).2 := vectorOfFn_apply _ side
/-- Cache each needed genuine line preparation once. -/
@[expose] public def preparations : Purelib.Data.Vector.DependentVector fun side : Fin 4 =>
    CurvePrepared (curves.get side) 0 1 :=
  .ofFn fun side => CurvePrepared.ofCurve (curves.get side) 0 1
/-- Adopt the same preparation under its exact original line-constructor equation. -/
@[expose] public def prepared (side : Fin 4) : CurvePrepared
    (Line.segment (endpoints.get side).1 (endpoints.get side).2) 0 1 :=
  (preparations.get side).cast (curve_original side)
/-- Read the same actual line's retained polynomial edge. -/
public abbrev edge (side : Fin 4) : PolynomialEdge := (prepared side).edge
/-- The actual line preparation has its full affine coordinate values. -/
public theorem edge_value (side : Fin 4) (time : Rational) : Path.value (edge side) (1 : Rational) time =
    (⟨(endpoints.get side).1.re + time * ((endpoints.get side).2.re - (endpoints.get side).1.re),
      (endpoints.get side).1.im + time * ((endpoints.get side).2.im - (endpoints.get side).1.im)⟩ : Pair Rational 1) :=
  congrArg₂ (fun real imaginary : Rational => (⟨real, imaginary⟩ : Pair Rational 1))
    (Line.segment_edge_real _ _ (prepared side) time) (Line.segment_edge_imaginary _ _ (prepared side) time)
/-- The actual affine corners have the same entire physical value as the original independent corner paths. -/
public theorem corner_values (side : Fin 4) (time : Rational) :
    Path.value (PhysicalSources.edge true side) (1 : Rational) time =
      Pair.scale ((DensePolynomial.constant (1 : Rational)).eval time)
        (Path.value (edge side) 1 time) := by
  have actual := PhysicalSources.corner_value side time
  rewrite [PhysicalSources.value] at actual
  dsimp only at actual
  have clearing := Jacobian.Corner.denominator_value side (⟨1, time⟩ : Canonical)
  dsimp only at clearing
  rewrite [clearing] at actual
  rewrite [DensePolynomial.eval_constant, edge_value, endpoints_original]
  dsimp only [endpointsAt] at *
  exact actual.trans (by apply Pair.ext <;> dsimp only [Pair.scale] <;> ring1)
/-- Cache the actual affine-corner derivative tables once outside coefficient readers. -/
private def partials : VectorData (VectorData (DensePolynomial Rational) 2) 4 :=
  vectorOfFn fun side => (edge side).derivatives
/-- The same retained derivative table has its genuine formal constructor. -/
private theorem partials_original (side : Fin 4) : partials.get side = (edge side).derivatives :=
  vectorOfFn_apply _ side
/-- True finite product differentiation identifies the physical and affine corner angular differentials. -/
private theorem coefficient (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.turning (PhysicalSources.edge true side) (PhysicalSources.edge true side).derivatives 1 time =
      Path.turning (edge side) (partials.get side) 1 time := by
  have inside : ((Connectors.whole true side).comparisons.get 1).interval.Contains time := by
    change _ ≤ time ∧ time ≤ _
    rewrite [(Connectors.interval_unit true side 1).1,
      (Connectors.interval_unit true side 1).2]
    exact ⟨lower, upper⟩
  have actualNonzero := Path.value_ne_zero
    ((Connectors.whole true side).comparisons.get 1).traversal.cover 1 inside
  have nonzero : Path.value (edge side) 1 time ≠ 0 := by
    intro zero
    have originalZero := corner_values side time
    rewrite [zero] at originalZero
    exact actualNonzero (originalZero.trans (by
      rewrite [DensePolynomial.eval_constant]
      exact Pair.scale_one 0))
  exact Path.turning_scale_of_values (edge side) (PhysicalSources.edge true side)
    (DensePolynomial.constant 1) (partials.get side) (PhysicalSources.edge true side).derivatives
    (partials_original side) rfl 1 (by decide) (corner_values side) time nonzero
    (by rewrite [DensePolynomial.eval_constant]; decide)
/-- The SAME original physical corner source program admits the actual affine Jacobian-ray angular coefficient. -/
private theorem admitted (side : Fin 4) :
    (PhysicalSources.source true side).program.Admits (fun time =>
      (⟨Path.turning (edge side) (partials.get side) 1 time, 0⟩ : Canonical)) :=
  (PhysicalSources.original_admitted true side).congr fun time lower upper =>
    congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical)) (coefficient side time lower upper)
/-- The same actual line position equals its own cleared edge value. -/
public theorem position (side : Fin 4) (time : Rational) :
    (prepared side).position 1 time = Path.value (edge side) 1 time := by
  rewrite [edge_value]
  apply Pair.ext
  · change ((Line.segment (endpoints.get side).1 (endpoints.get side).2).point time).re = _
    rewrite [Line.segment_point]
    rfl
  · change ((Line.segment (endpoints.get side).1 (endpoints.get side).2).point time).im = _
    rewrite [Line.segment_point]
    rfl
/-- Original line parameter and quotient derivatives identify its actual source coefficient. -/
private theorem line_coefficient (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (prepared side).turningCoefficient 1 time =
      (⟨Path.turning (edge side) (partials.get side) 1 time, 0⟩ : Canonical) := by
  have inside : ((Connectors.whole true side).comparisons.get 1).interval.Contains time := by
    change _ ≤ time ∧ time ≤ _
    rewrite [(Connectors.interval_unit true side 1).1,
      (Connectors.interval_unit true side 1).2]
    exact ⟨lower, upper⟩
  have oldNonzero := Path.value_ne_zero
    ((Connectors.whole true side).comparisons.get 1).traversal.cover 1 inside
  have nonzero : (prepared side).position 1 time ≠ 0 := by
    rewrite [position]
    intro zero
    have originalZero := corner_values side time
    rewrite [zero, DensePolynomial.eval_constant] at originalZero
    exact oldNonzero (originalZero.trans (Pair.scale_one 0))
  have actual := (prepared side).edge_turning_parameter (by decide)
    (partials.get side) (partials_original side) time (Line.segment_defined _ _ time) nonzero
  dsimp only [CurvePrepared.turningCoefficient]
  rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1]
  apply Purelib.Data.Gaussian.Basic.ext
  · change (1 - 0 : Rational) * _ = _
    rewrite [show (1 - 0 : Rational) = 1 by decide, one_mul]
    exact actual.symm
  · rfl
/-- The same physical corner program admits its actual rational affine line coefficient. -/
public theorem line_admitted (side : Fin 4) :
    (PhysicalSources.source true side).program.Admits ((prepared side).turningCoefficient 1) :=
  (admitted side).congr fun time lower upper => (line_coefficient side time lower upper).symm

end Affine

end Jacobian.Boundary.PhysicalSources

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
