module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources.Chords
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsSlope

import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Rat.Interval.Basic
public import Purelib.Examples.RationalFunctions.MappedBoxSewing
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Bounds.Horner
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Data.List.OfFn.Basic
import Purelib.RationalFunctions.Curve.Turning.Expression
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.RationalFunctions.Ascending.Rational.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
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
namespace Whole
open Purelib.Data.List.OfFn.Basic (length_ofFn getElem_ofFn)
/-- The same original whole source and retained physical-leaf output folds acquire their genuine cover meaning.
The normalized interval word is a finite certificate witness for the
original affine partition. It is local to this construction and erased by
the existing output-comparison operation; no unused runtime table is added.
-/
public def coverMeanings : DependentVector (fun root : Fin 4 => Equivalence.NamedEquivalent
    (banks.get root).output.name (Slope.sourceOutput.get root).name) := .ofFn fun root =>
  let reciprocal : Rational := ((1 : Rational) - 0)⁻¹
  let normalized := List.ofFn fun index : Fin (leaves.get root).length =>
    Partition.Affine.normalize ⟨0, 1⟩ reciprocal rfl ((physical.get root) index)
  (banks.get root).output_equivalent_ofObservations
    (positive := natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
    (retained.get root).output.edgePartials
    (retained.get root).output.edgePartials_eq (vectorOfFn_apply _ root) rfl rfl (by decide)
    (fun time _ _ => domain root _) reciprocal rfl normalized length_ofFn
    (fun index => getElem_ofFn _ (Fin.cast (show normalized.length = (leaves.get root).length from
      length_ofFn) index) index.isLt)
    (Slope.sourceWord.get root) (vectorOfFn_apply _ root)
    (Slope.sourceOutput.get root) (Slope.sourceOutput_original root)
    (Traces.Sources.sourceGeometric.get root) (Slope.sourceGeometric.get root)
    (vectorOfFn_apply _ root) (vectorOfFn_apply _ root)
/-- Both original physical source owners are compared through the same saved cover and chord whole folds. -/
@[expose] public def meanings : DependentVector (fun root : Fin 4 => Equivalence.NamedEquivalent
    (angularObservations.get root).name (Slope.targetOutput.get root).name) := .ofFn fun root =>
  (Traces.Sources.comparisons.get root).trans
    ((coverMeanings.get root).trans (Slope.meanings.get root))
end Whole

end Chords

end Sources

end Traces

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
