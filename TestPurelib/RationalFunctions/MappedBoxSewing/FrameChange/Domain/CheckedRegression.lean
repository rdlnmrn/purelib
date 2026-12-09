module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Area
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources.Chords
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsSlope
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsWhole
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsRadial
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchorsSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchorsObservations
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchorsSource
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Cycle
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Tangent
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Corner
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Core
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
import Purelib.Geometry.Rational.Box.Polynomial.Green
import Purelib.Geometry.Surfaces.Triangulation.Face.Radial
import Purelib.Geometry.Plane.Point.Affine
import Purelib.RationalFunctions.Curve.Differential
import Purelib.RationalFunctions.Multivariate.Reciprocal.Bounds
import Purelib.RationalFunctions.Multivariate.Composition.Realization

import Purelib.RationalFunctions.Curve.Turning.Frame

import Purelib.Integration.Partition.Interval.Bisection
import Purelib.Data.Int.Arithmetic
import Purelib.Topology.Surface.Triangulation.Link.Path
import Purelib.Topology.Surface.Triangulation.Boundary.Components
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Coordinates
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Source
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Contraction
import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression.Source.Path
import Purelib.Data.List.Flatten
import Purelib.Geometry.Rational.Plane.Turn.Path.Cut
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic
import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Plane.Metric.Lifted
import Purelib.Geometry.Plane.Point.RationalMap.Contraction
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Polynomial.Dense.Gaussian.Path.Segment.Coordinate
import Purelib.Geometry.Rational.Polygon.Turning.Realization
import Purelib.Topology.Surface.Triangulation.Boundary
import Purelib.Geometry.Surfaces.Triangulation.Turning.Vertex
import Purelib.Geometry.Surfaces.Triangulation.Turning.Path
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Holonomy
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Angular
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Geometry.Plane.Metric.Pullback
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source.Observation
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement.Source
import Purelib.Data.List.Permutation
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Reparameterization
import Purelib.Algebra.Ring.IntCast
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
import Purelib.RationalFunctions.Curve.Turning.Scale
import Purelib.RationalFunctions.Curve.Scale
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Polynomial.Multivariate.Rational.Dense
import Purelib.Polynomial.Dense.Rational.Substitution.Affine
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Algebra.Quadratic.Pair.L1
import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Path.Output
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Program.Word
import Purelib.Topology.Chain.PathBoundary
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source
import Purelib.RationalFunctions.Curve.Turning.Program
import Purelib.RationalFunctions.Curve.Canonical.Line.Weights.Program
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve.Geodesic
import Purelib.Geometry.Plane.Metric.Connection.Geodesic
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding
import Purelib.RationalFunctions.Curve.Turning.Clearance
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Rat.Geometric.Contraction
import Purelib.Data.Rat.List.Minimum
import Purelib.Polynomial.Bounds.Horner
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover.Chords
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Coefficients
import Purelib.Polynomial.Dense.Derivative
import Purelib.RationalFunctions.Curve.Turning.Restriction
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.RationalFunctions.Curve.Turning.Expression
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Pullback
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Source.Bank
import Purelib.Geometry.Plane.Metric.Connection.Scaled.Integral.Sewing
import Purelib.Geometry.Plane.Metric.Connection.Scaled.Pullback
import Purelib.Geometry.Plane.Point.RationalMap.ThirdDerivatives
import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.RationalFunctions.Multivariate.Identity
import Purelib.RationalFunctions.Curve.Canonical.Circle.Inverse
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Geometry.Plane.Metric.Connection.Differential
import Purelib.Geometry.Plane.Metric.Field.Constant
import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.Conformal
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Pullback
import Purelib.Geometry.Plane.Metric.Euclidean
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Plane.Point.RationalMap.OneForm
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Data.List.Path
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Rational.Box.Polynomial.Integral
import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Polynomial.Multivariate.Composition
import Purelib.Polynomial.Multivariate.Rational.Bounds
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Topology.Surface.Triangulation.Edge
import Purelib.Data.Rat.Interval.Partition.Chain
import Purelib.Data.Gaussian.Components.Basic
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Integration.Program.Gaussian.Admission.Reversal
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Geometry.Plane.Metric.Frame.Segment
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Parameter
import Purelib.Geometry.Triangles.Metric.Lifted
import Purelib.Geometry.Triangles.Metric
import Purelib.Geometry.Triangles.Metric.Direction
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Integration.Program.Gaussian.Admission.Restriction
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.RationalFunctions.Curve.Canonical.Line.Program
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Polynomial.Ascending.Rational.Reciprocal
import Purelib.Polynomial.Ascending.Rational.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources
import Purelib.RationalFunctions.Curve.Canonical.Circle.Source.Affine
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Program
import Purelib.Data.List.Fold
import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source
import Purelib.RationalFunctions.Multivariate.Reciprocal.Box
import Purelib.RationalFunctions.Multivariate.Reciprocal.Box.Horner
import Purelib.Data.Rat.Bounds.Square
import Purelib.RationalFunctions.Multivariate.Restriction
import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
import Purelib.Polynomial.Ascending.Rational.Dense
import Purelib.Polynomial.Multivariate.Rational.Restriction
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
import Purelib.Polynomial.Dense.Rational.Extensionality
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.List.Append
import Purelib.Integration.Program.Gaussian.Reversal
import Purelib.Data.List.Reverse
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Plane.Point.RationalMap.Composition
import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.Integration.Program.Gaussian.Arithmetic
import Purelib.Integration.Program.Gaussian.Cached.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Polynomial.Dense.Basic
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Geometry.Triangles.Metric.Sector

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
open Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
open Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces

/-- The nonconstant chart frame gives each original angular program its actual retained curve meaning. -/
example (side : Fin 4) : (angularPrograms.get side).Admits
    ((retained.get side).output.outputPrepared.turningCoefficient 1) := turning_admitted side

/-- One of the same four physical traces changes direction on its original full side interval. -/
example : (retained.get 1).output.horizontal.curve.point 0 ≠ (retained.get 1).output.horizontal.curve.point 1 :=
  endpoints_distinct

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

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
/-- The same independently retained original moving-frame output is compared with an actual physical trace source. -/
example (side : Fin 4) : Equivalence.NamedEquivalent
    (angularObservations.get side).name (banks.get side).output.name := comparisons.get side

namespace Chords
/-- The new actual mapped raw-chord programs retain the same original physical geometry and genuine admissions. -/
example (side : Fin 4) (index : Fin (leaves.get side).length) :
    ((chordSources.get side).programs index).Admits
      (((geometry.get side).preparations.get index).turningCoefficient 1) := admitted side index

/-- Each original raw-chord head belongs to its same actually retained source program. -/
example (side : Fin 4) (index : Fin (leaves.get side).length) :
    (chordSources.get side).heads index = ((chordSources.get side).programs index).output :=
  (chordSources.get side).head_original index

end Chords

end Sources

end Traces

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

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
namespace Slope
open Purelib.Polynomial
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Data.List
variable (root : Fin 4)

/-- The actual common radius is derived from the same source quotient bound and original strict floor. -/
example (index : Fin (leaves.get root).length) : (slopes.get root).radii index =
    HalfPlane.ratioRadius
      (((slopes.get root).values.get index).get 0).numeratorBounds ((slopes.get root).floors index 0) :=
  (slopes.get root).radius_original index
open Purelib.Data.List.OfFn.Basic (map_ofFn ofFn_congr)
open Purelib.Approximation.Gaussian.Coherent.Additive

/-- Actual retained source, cell and primitive caches derive the physical-leaf/chord output comparison. -/
example : Equivalence.NamedEquivalent (sourceOutput.get root).name (targetOutput.get root).name :=
  meanings.get root

end Slope

end Chords

end Sources

end Traces

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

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
/-- The actual original moving-frame angular output has the derived same-trace raw-chord word meaning. -/
example (root : Fin 4) : Equivalence.NamedEquivalent
    (angularObservations.get root).name (Slope.targetOutput.get root).name := meanings.get root

end Whole

end Chords

end Sources

end Traces

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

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
namespace Radial
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Geometry.Rational.Polygon.Turning (Segment)
open Purelib.Geometry.Rational.Polygon
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Projective.Homography
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial (CellPrograms)
open Purelib.Data.List.OfFn.Basic (ofFn_congr map_ofFn)
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Data.List
open Purelib.Integration
/-- Each actual normalized row retains the complete signed full turn of its same raw chord scan. -/
example (root : Fin 4) (index : Fin (leaves.get root).length) :
    ((segments.get root).get index).comparison.traversal.turn =
      ((geometry.get root).comparisons.get index).traversal.turn :=
  ((segments.get root).get index).turn_eq

/-- Both original outputs are preserved in the derived same-source interval comparison. -/
example (root : Fin 4) : Equivalence.NamedEquivalent
    (angularObservations.get root).name (intervalOutput root).name := physicalIntervalMeanings.get root

/-- The two original complete outputs retain their geometrically derived source comparison. -/
example (root : Fin 4) : Equivalence.NamedEquivalent
    (angularObservations.get root).name (normalizedOutput root).name := physicalNormalizedMeanings.get root

end Radial

end Chords

end Sources

end Traces

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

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
namespace Anchors
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.RationalFunctions.Curve.Canonical
open Line.Radial
open Line.Radial.Diamond.Source
open Purelib.Geometry.Rational.Polygon
open Purelib.Geometry.Rational.Polygon.Turning
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Topology.Chain
open Purelib.Data.List.OfFn.Basic (ofFn_congr)
open Purelib.Data.List.Map (map_congr_left)
/-- The physical comparison preserves both supplied whole observations and its actual signed coefficient. -/
example (root : Fin 4) : Equivalence.NamedEquivalent
    (angularObservations.get root).name (readings root).name := physicalCanonicalMeanings.get root

end Anchors

end Chords

end Sources

end Traces

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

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
namespace Traces.Sources.Chords.Anchors.Sewing
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Algebra.Ring
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Chords
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
/-- The genuine physical correction word retains its original whole output and derived signed reading. -/
example : NamedEquivalent angularOutput.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (signedCount : Canonical)) canonicalFolds.1).name :=
  source_meaning

end Traces.Sources.Chords.Anchors.Sewing

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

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
namespace Jacobian.Boundary
open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Traces.Sources.Chords.Anchors
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Reversal)
/-- Both original filling families remain indexed by the same physical side/corner occurrences. -/
example (side : Fin 4) : Grid.Filled (sideGrid side) × Grid.Filled (cornerGrid side) :=
  ⟨sideFillings.get side, cornerFillings.get side⟩

end Jacobian.Boundary

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
