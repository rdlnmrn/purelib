module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing

import Purelib.Geometry.Plane.Point.RationalMap.OneForm
import Purelib.Geometry.Rational.Box.Polynomial.Rational.Sewing
import Purelib.Geometry.Rational.Box.Polynomial.Rational.Pullback
import Purelib.Geometry.Plane.Metric.Connection.Scaled.Conformal
import Purelib.Geometry.Plane.Metric.Connection.Scaled.Integral.Sewing
import Purelib.Geometry.Plane.Metric.Connection.Geodesic.Sewing
import Purelib.Geometry.Plane.Metric.Connection.Transport.Boundary
import Purelib.Geometry.Plane.Metric.Connection.Conformal.Square
import Purelib.Geometry.Plane.Metric.Field.Conformal.AffineSquare
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Integration.Program.Gaussian.Rational
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Vector.Basic
import Purelib.Data.List.Permutation
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Topology.Surface.Triangulation.Euler
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.RationalFunctions.Curve.Differential
import Purelib.RationalFunctions.Curve.Product
import Purelib.Polynomial.Dense.Gaussian.Components
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.RationalFunctions.Curve.Turning.Scale
import Purelib.RationalFunctions.Curve.Turning.Clearance
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning.Loop
import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Loop
import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Source
import Purelib.RationalFunctions.Curve.Canonical.Circle.Source
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchor.Unit
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Data.List.OfFn.Basic
import Purelib.Examples.RationalFunctions.CircleQuarterTurning
import Purelib.Tactic.Ring

/-!
# Two varying mapped boxes with a genuine nonzero common source

The maps (x/(1+x),y) and (1/2+x/(1+x),y) cover the two
halves of the original unit box. Both pull back the same original form
dY/(1+X). The shared original sides carry the independent nonzero
sources 2/3 and -2/3 with actual complementary parameters.
-/

namespace TestPurelib.RationalFunctions.MappedBoxSewing

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Constants (imaginaryUnit)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.List
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Examples.RationalFunctions.CircleQuarterTurning
  (prepared0 prepared1 prepared2 prepared3 reduction0 reduction1 reduction2 reduction3 original_crossings)
open Purelib.Polynomial.Ascending.Rational.Evaluation (scalarEval scalarEvalCoefficients)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.RationalMap
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Geometry.Rational.Box
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Integration
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Topology.Mesh.IndexedQuadrilaterals (IndexedQuadrilateral)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

open Purelib.Examples.RationalFunctions.MappedBoxSewing
open Purelib.Geometry.Plane.Metric.Field.Conformal
open Purelib.Geometry.Plane.Metric.Connection
open Metric.Connection.Transport
open Purelib.Polynomial.Ascending.Rational
open Purelib.Geometry.Plane.Metric
open Turn.Path
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

/-- The signed frame law reads the same original curvature, geodesic and corner output object. -/
example : Equivalence.NamedEquivalent gaussBonnetOutput.name frameTarget.name := frame_assembly

/-- All eight actual mapped sides retain genuine same-boundary source/transport comparisons. -/
example (cell : Fin 2) (side : Fin 4) : Equivalence.NamedEquivalent
    ((sideObservations.get cell).get side).name ((transportOutputs.get cell).get side).name :=
  transport_source_equivalent cell side

/-- The actual moving cell retains its unchanged original curvature-area cache and genuine new boundary comparison. -/
example : Equivalence.NamedEquivalent (localComparisons.get 0).area.name movingOutput.name := by
  let first := movingLocalStokes.val.area
  let last := movingLocalStokes.val.sides
  have firstRead : Equivalence.NamedEquivalent (localComparisons.get 0).area.name first.name :=
    Eq.ndrec (motive := fun output : CoherentNamed =>
      Equivalence.NamedEquivalent (localComparisons.get 0).area.name output.name)
      (Equivalence.NamedEquivalent.refl (localComparisons.get 0).area.name) movingLocalStokes.property.1.symm
  have lastRead : Equivalence.NamedEquivalent last.name movingOutput.name :=
    Eq.ndrec (motive := fun output : CoherentNamed => Equivalence.NamedEquivalent last.name output.name)
      (Equivalence.NamedEquivalent.refl last.name) movingLocalStokes.property.2
  exact firstRead.trans (movingLocalStokes.val.comparison.trans lastRead)

/-- Actual local Green, geodesic admissions and incidence derive the corrected varying-frame source assembly. -/
example : Equivalence.NamedEquivalent gaussBonnetOutput.name movingFrameTarget.name := moving_frame_assembly

/-- The actual clockwise moving side has a negative quarter raw reading and zero positive-cut crossings. -/
example : (movingScanComparisons.get 1).traversal.turn = quarterTurn.inverse ∧
    (movingScanComparisons.get 1).traversal.crossings = 0 ∧
    (movingScanPreparations.get 1).edge.doubledWinding = -1 := moving_scanned_readings 1

/-- Actual raw programs, corner carries and original topology give the same corrected Euler normalization. -/
example : principalAtlasRaw = 4 * principalAtlasTangentCharge.winding ∧
    principalAtlasRaw + 4 * atlasCornerCorrectionSum = 4 * triangleOwner.eulerCharacteristic ∧
    signedAtlasTangentCharge = Turn.Lifted.integerTurns (by decide) triangleOwner.eulerCharacteristic :=
  ⟨principal_atlas_raw_normalization, corrected_atlas_raw_euler, signed_atlas_euler⟩

/-- Genuine source admissions and area sewing agree with the independently derived moving tangent charge. -/
example : Equivalence.NamedEquivalent movingFrameTarget.name
    (Multiple.intMultiple signedAtlasTangentCharge.winding realCornerOutput).name := moving_frame_euler_source

/-- Actual unchanged moving-area and curvature observations are nonzero by source FTC, independently of frame charge. -/
example : (Equivalence.NamedEquivalent movingSummed.val.area.name
    (CoherentNamed.Coherence.exact 0).name → False) ∧
    (Equivalence.NamedEquivalent curvatureOutput.name (CoherentNamed.Coherence.exact 0).name → False) := by
  constructor
  · intro zero
    rewrite [movingSummed.property.1] at zero
    exact area_outputs_nonzero.2 zero
  · exact curvature_output_nonzero

end TestPurelib.RationalFunctions.MappedBoxSewing
