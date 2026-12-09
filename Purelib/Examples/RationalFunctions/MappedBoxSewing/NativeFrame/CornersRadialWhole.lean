module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersRadialCore
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersRadialProgramme
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersRadialProgrammeCells

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.NormalizedOutput
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeCornersOutput

import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source.Observation
public import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Bounds.Horner
import Purelib.Integration.Program.Gaussian.Rational.Affine
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
public import Purelib.Approximation.Gaussian.Name.Coherent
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
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Polygon.Turning (Segment Realization)
open Purelib.Geometry.Rational.Polygon.Turning.Realization (Sources)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
namespace Jacobian.Boundary.SurfaceReference.NativeFrame.Corners.Radial.Whole

open Jacobian.Boundary.PhysicalSources

/-- The first unchanged corner is its genuine bounded occurrence in the original alternating physical word. -/
@[expose] public def zeroRow : Fin Connectors.word.length := ⟨1, by decide⟩

/-- The second unchanged corner retains its genuine bounded position in that same original physical word. -/
@[expose] public def oneRow : Fin Connectors.word.length := ⟨3, by decide⟩

/-- Retain both unchanged original radial row outputs and the two genuinely new shifted radial whole outputs. -/
@[expose] public def outputs : VectorData CoherentNamed 4 :=
  .cons (Normalized.Output.rowOutputs zeroRow) (.cons (Normalized.Output.rowOutputs oneRow)
    (.cons (Programme.Cells.observed 0).summary.folds.1 (.cons (Programme.Cells.observed 1).summary.folds.1 .nil)))

/-- The exact complete comparison family retains each original physical observation and its same radial output. -/
@[expose] public def Comparison (side : Fin 4) := NamedEquivalent
  (Relative.Corners.Output.originalObservation side).output.name (outputs.get side).name

/-- The unchanged first corner reuses both original completed whole and radial-row controllers. -/
private def zero : Comparison 0 := by
  have result := Normalized.Output.physicalRowCompared zeroRow
  change NamedEquivalent (Normalized.Output.physicalHead true 0).name
    (Normalized.Output.rowOutputs zeroRow).name at result
  exact Eq.ndrec (motive := fun output : CoherentNamed => NamedEquivalent output.name
    (Normalized.Output.rowOutputs zeroRow).name) result
      (Relative.Corners.Output.original_observation_head 0).symm

/-- The unchanged second corner reuses the original physical and normalized rows without replaying a factory. -/
private def one : Comparison 1 := by
  have result := Normalized.Output.physicalRowCompared oneRow
  change NamedEquivalent (Normalized.Output.physicalHead true 1).name
    (Normalized.Output.rowOutputs oneRow).name at result
  exact Eq.ndrec (motive := fun output : CoherentNamed => NamedEquivalent output.name
    (Normalized.Output.rowOutputs oneRow).name) result
      (Relative.Corners.Output.original_observation_head 1).symm

/-- Compare each original physical-corner observation to its same native radial row with genuine saved controllers. -/
public def comparisons : DependentVector Comparison :=
  .cons zero (.cons one
    (.cons (Programme.Cells.physical_meaning 0) (.cons (Programme.Cells.physical_meaning 1) .nil)))

/-- Read the completed physical-to-radial comparison with its full same input and output owners. -/
@[expose] public def meaning (side : Fin 4) : Comparison side := comparisons.get side

end Jacobian.Boundary.SurfaceReference.NativeFrame.Corners.Radial.Whole

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
