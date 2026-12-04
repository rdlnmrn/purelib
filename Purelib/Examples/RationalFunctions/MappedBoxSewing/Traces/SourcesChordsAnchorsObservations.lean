module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchorsSewing

import Purelib.Approximation.Gaussian.Coherent.Additive
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Nat.Order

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
namespace Traces.Sources.Chords.Anchors.Observations

open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

/-- Adopt the same saved initial Prefix, completed head and both whole endpoint folds. -/
public def initialAt (side : Fin 4) : Endpoint.Observation canonical canonicalFolds (firstPhases side) :=
  Endpoint.Observation.ofCaches (firstPrefixes.get side) (firstPrefixOutputs side)
    (firstPrefixOutput_original side) (firstRaw side) (firstRaw_output side)
    (firstRaw_geometric side) (firstEndpoints side) (vectorOfFn_apply _ side)

/-- Adopt the independently saved terminal Prefix, completed head and both original endpoint folds. -/
public def terminalAt (side : Fin 4) : Endpoint.Observation canonical canonicalFolds (lastPhases side) :=
  Endpoint.Observation.ofCaches (lastPrefixes.get side) (lastPrefixOutputs side)
    (lastPrefixOutput_original side) (lastRaw side) (lastRaw_output side)
    (lastRaw_geometric side) (lastEndpoints side) (vectorOfFn_apply _ side)

/-- Retain the four original initial observations once in their genuine endpoint-indexed family. -/
@[expose] public def initials : DependentVector fun side : Fin 4 =>
    Endpoint.Observation canonical canonicalFolds (firstPhases side) := .ofFn initialAt

/-- Retain the four independently supplied terminal observations without replacing any source cache. -/
@[expose] public def terminals : DependentVector fun side : Fin 4 =>
    Endpoint.Observation canonical canonicalFolds (lastPhases side) := .ofFn terminalAt

/-- Every typed initial endpoint is the exact original Prefix, head, raw pair and included-cut fold. -/
private theorem initial_original (side : Fin 4) : initials.get side =
    Endpoint.Observation.ofCaches (firstPrefixes.get side) (firstPrefixOutputs side)
      (firstPrefixOutput_original side) (firstRaw side) (firstRaw_output side)
      (firstRaw_geometric side) (firstEndpoints side) (vectorOfFn_apply _ side) :=
  DependentVector.ofFn_get _ side

/-- The typed terminal endpoint retains its same independent complete original cache tuple. -/
private theorem terminal_original (side : Fin 4) : terminals.get side =
    Endpoint.Observation.ofCaches (lastPrefixes.get side) (lastPrefixOutputs side)
      (lastPrefixOutput_original side) (lastRaw side) (lastRaw_output side)
      (lastRaw_geometric side) (lastEndpoints side) (vectorOfFn_apply _ side) :=
  DependentVector.ofFn_get _ side

/-- The initial observation reads the same already completed original included-cut endpoint pair. -/
private theorem initial_fold (side : Fin 4) : (initials.get side).fold = firstEndpoints side :=
  (congrArg Endpoint.Observation.fold (initial_original side)).trans
    (Endpoint.Observation.ofCaches_readback (firstPrefixes.get side) (firstPrefixOutputs side)
      (firstPrefixOutput_original side) (firstRaw side) (firstRaw_output side)
      (firstRaw_geometric side) (firstEndpoints side) (vectorOfFn_apply _ side)).2.2.2

/-- The terminal observation reads its same independently retained original included-cut endpoint pair. -/
public theorem terminal_fold (side : Fin 4) : (terminals.get side).fold = lastEndpoints side :=
  (congrArg Endpoint.Observation.fold (terminal_original side)).trans
    (Endpoint.Observation.ofCaches_readback (lastPrefixes.get side) (lastPrefixOutputs side)
      (lastPrefixOutput_original side) (lastRaw side) (lastRaw_output side)
      (lastRaw_geometric side) (lastEndpoints side) (vectorOfFn_apply _ side)).2.2.2

/-- Genuine physical endpoint incidence transports the complete terminal observation into the next side's index. -/
private def shared (side : Fin 4) :
    Endpoint.Observation canonical canonicalFolds (firstPhases (Sewing.following side)) :=
  (terminals.get side).cast (Sewing.phase_meets side)

/-- Adjacent typed observations retain their independent caches and have the same actual whole endpoint fold. -/
private theorem shared_fold (side : Fin 4) :
    (shared side).fold = (initials.get (Sewing.following side)).fold :=
  (Endpoint.Observation.cast_fold (Sewing.phase_meets side) (terminals.get side)).trans
    ((terminal_fold side).trans ((Sewing.endpoint_meets side).trans
      (initial_fold (Sewing.following side)).symm))

/-- The same physical side output has its genuine scanner reading between the two saved typed endpoint observations.

The actual nonlinear Trace comparison, normalized source word and full
scanner count supply the reading. Only original cache readbacks identify
the typed endpoints; no source, geometric, period or balance relation is
supplied as a premise.
-/
private def side_reading (side : Fin 4) : Endpoint.Reading (angularObservations.get side)
    (initials.get side).fold.1 (terminals.get side).fold.1 canonicalFolds.1
      (scans.get side).traversal.crossings := by
  dsimp only [Endpoint.Reading]
  rewrite [initial_fold, terminal_fold]
  exact Eq.ndrec (motive := fun target : CoherentNamed =>
    NamedEquivalent (angularObservations.get side).name target.name)
      (physicalCanonicalMeanings.get side) (Sewing.reading_original side)

/-- The saved physical side source reaches the next actual retained initial anchor with its complete signed count.

The endpoint transport is justified by the original four physical sides'
whole-curve incidence. Both original endpoint tuples and the original
physical output remain retained; no principal seam arc is substituted.
-/
private def adjacent_reading (side : Fin 4) : Endpoint.Reading (angularObservations.get side)
    (initials.get side).fold.1 (initials.get (Sewing.following side)).fold.1 canonicalFolds.1
      (scans.get side).traversal.crossings := by
  have meeting : (terminals.get side).fold = (initials.get (Sewing.following side)).fold :=
    (Endpoint.Observation.cast_fold (Sewing.phase_meets side) (terminals.get side)).symm.trans
      (shared_fold side)
  exact Eq.ndrec (motive := fun last : CoherentNamed × GeometricApproximation =>
    Endpoint.Reading (angularObservations.get side) (initials.get side).fold.1 last.1 canonicalFolds.1
      (scans.get side).traversal.crossings) (side_reading side) meeting

end Traces.Sources.Chords.Anchors.Observations

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
