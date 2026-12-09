module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources

import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
public import Purelib.RationalFunctions.Curve.Turning
public import Purelib.Data.Rat.Interval.Basic
import Purelib.Geometry.Plane.Metric.Connection.Scaled
public import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
public import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Polynomial.Bounds.Horner
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover.Chords
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Coefficients
import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Polynomial.Ascending.Rational.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources
import Purelib.Data.Gaussian.Basic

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
namespace Sources
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Data.Rat.List
open Purelib.Data.Rat.Geometric
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Integration
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
namespace Chords
/-- The same actual composed trace denominator is globally one by its original retained coefficient table. -/
public theorem domain (side : Fin 4) (time : Rational) :
    (retained.get side).output.outputCurve.denominatorAt time ≠ 0 := by
  rewrite [output_curve_original, denominator_value]
  decide
/-- Construct only missing shared chord geometry on each same retained original physical cover. -/
@[expose] public def geometry : DependentVector (fun side => CoverSources.Chords (banks.get side)) :=
  .ofFn fun side => CoverSources.Chords.prepare (banks.get side) (fun _ time _ => domain side time)
/-- Original strict source cells keep their same actual physical-curve denominator domains. -/
public theorem domains (side : Fin 4) (index : Fin (leaves.get side).length) (time : Rational)
    (_inside : ((leaves.get side)[index.val]'index.isLt).1.Contains time) :
    (retained.get side).output.outputCurve.denominatorAt time ≠ 0 := domain side time
/-- Compute only the missing source coefficient arrays from the same shared geometric endpoint and floor caches. -/
@[expose] public def coefficients : DependentVector (fun side => SegmentSources.Coefficients
    (geometry.get side).first (geometry.get side).last (geometry.get side).minima) := .ofFn fun side =>
  let actual := geometry.get side
  SegmentSources.Coefficients.prepare actual.first actual.last actual.minima
/-- The raw chord source bank retains its same original physical source cells and exact quotient-cache indices. -/
@[expose] public def Bank (side : Fin 4) : Type 1 := SegmentSources
  (fun _ => (retained.get side).output.outputCurve)
  (fun index => ((leaves.get side)[index.val]'index.isLt).1)
  (geometry.get side).source (geometry.get side).cell (geometry.get side).first (geometry.get side).last
  (geometry.get side).first_point (geometry.get side).last_point (domains side)
  (geometry.get side).curves (geometry.get side).curves_original
  (fun index => (geometry.get side).preparations.get index)
  (geometry.get side).pivots (geometry.get side).pivots_source (geometry.get side).minima
  (coefficients.get side).ceilings (geometry.get side).minima_source (coefficients.get side).ceiling_original
  (coefficients.get side).expressions (coefficients.get side).expression_original
  (coefficients.get side).numeratorBounds (coefficients.get side).numerator_original
  (coefficients.get side).reciprocals (coefficients.get side).reciprocal_original
  (coefficients.get side).scaledNumerators (coefficients.get side).residuals
  (coefficients.get side).scaled_original (coefficients.get side).residual_original
  (coefficients.get side).blocks (coefficients.get side).block_original
/-- Genuine retained physical geometry derives only the missing original raw-chord programs, views and heads. -/
public def prepare (side : Fin 4) : Bank side := SegmentSources.ofCoefficients
  (fun _ => (retained.get side).output.outputCurve)
  (fun index => ((leaves.get side)[index.val]'index.isLt).1)
  (geometry.get side).source (geometry.get side).cell (geometry.get side).first (geometry.get side).last
  (geometry.get side).first_point (geometry.get side).last_point (domains side)
  (geometry.get side).curves (geometry.get side).curves_original
  (fun index => (geometry.get side).preparations.get index)
  (geometry.get side).pivots (geometry.get side).pivots_source (geometry.get side).minima
  (geometry.get side).minima_source (coefficients.get side)
/-- Retain all four missing original raw-chord source banks outside later comparison and observation callbacks. -/
@[expose] public def chordSources : DependentVector Bank := .ofFn prepare
/-- Every retained original raw chord program has its genuine actual physical angular admission. -/
public theorem admitted (side : Fin 4) (index : Fin (leaves.get side).length) :
    ((chordSources.get side).programs index).Admits
      (((geometry.get side).preparations.get index).turningCoefficient 1) :=
  (chordSources.get side).admitted index

end Chords

end Sources

end Traces

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
