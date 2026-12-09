module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.SidesRadialCore
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.SidesRadialProgramme
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.SidesRadialProgrammeCells

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Source
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Scans
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Endpoints

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core

import Purelib.Approximation.Gaussian.Coherent.Additive
public import Purelib.Geometry.Rational.Polygon.Turning.Realization
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source.Observation
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Rat.Interval.Basic
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Bounds.Horner
import Purelib.Integration.Program.Gaussian.Rational.Affine
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence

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
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Polygon.Turning (Segment Realization Chain)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Traces.Sources.Chords
namespace Jacobian.Boundary.SurfaceReference.NativeFrame.Sides.Radial.Period

open Traces.Sources.Chords

/-- The same complete raw comparison is retained by the exact original bounded row lookup. -/
public theorem scan_original (entry : Fin 2) : Sides.Radial.scans.get entry =
    Scans.scans.get (shifted.get entry) := by
  dsimp only [Sides.Radial.scans]
  exact DependentVector.ofFn_get _ entry

/-- The same retained raw scan reads its own original native initial direction. -/
public theorem first_phase (entry : Fin 2) : (Sides.Radial.scans.get entry).traversal.initial.direction =
    (Scans.scans.get (shifted.get entry)).traversal.initial.direction :=
  congrArg (fun comparison : Path.Winding.Comparison (Sides.Radial.prepared entry).edge 1 =>
    comparison.traversal.initial.direction) (scan_original entry)

/-- Every complete first endpoint tuple is an erased phase cast of that same old native observation. -/
@[expose] public def firsts : DependentVector fun entry : Fin 2 => Endpoint.Observation Anchors.canonical
    Anchors.canonicalFolds (Sides.Radial.scans.get entry).traversal.initial.direction := .ofFn fun entry =>
  (Endpoints.initials.get (shifted.get entry)).cast (first_phase entry).symm

/-- Each complete first tuple retains both actual old endpoint folds. -/
public theorem first_fold (entry : Fin 2) : (firsts.get entry).fold =
    (Endpoints.initials.get (shifted.get entry)).fold := by
  dsimp only [firsts]
  rewrite [DependentVector.ofFn_get]
  exact Endpoint.Observation.cast_fold _ _

/-- The original normalized path terminal retains the actual terminal sample of its own native scan. -/
public theorem terminal_phase (entry : Fin 2) : (Programme.Cells.original entry).terminal =
    (Scans.scans.get (shifted.get entry)).traversal.terminal.direction :=
  (show (Programme.Cells.original entry).terminal = (segments.get entry).product from rfl).trans
    ((product_original entry).trans
      (congrArg (fun comparison : Path.Winding.Comparison (Sides.Radial.prepared entry).edge 1 =>
        comparison.traversal.terminal.direction) (scan_original entry)))

/-- Retain both actual complete old terminal tuples through only their genuine normalized-path endpoint transports. -/
@[expose] public def lasts : DependentVector fun entry : Fin 2 => Endpoint.Observation Anchors.canonical
    Anchors.canonicalFolds (Programme.Cells.original entry).terminal := .ofFn fun entry =>
  (Endpoints.terminals.get (shifted.get entry)).cast (terminal_phase entry).symm

/-- Both supplied terminal folds remain exactly those of the original native endpoint banks. -/
public theorem last_fold (entry : Fin 2) : (lasts.get entry).fold =
    (Endpoints.terminals.get (shifted.get entry)).fold := by
  dsimp only [lasts]
  rewrite [DependentVector.ofFn_get]
  exact Endpoint.Observation.cast_fold _ _

/-- The same single-segment chain retains its independent original signed raw count through source normalization. -/
public theorem original_crossings (entry : Fin 2) : (Programme.Cells.original entry).chain.crossings =
    (Scans.scans.get (shifted.get entry)).traversal.crossings := by
  have clause {base : Direction (1 : Rational)} {lift : Lifted (1 : Rational)}
      (segment : Segment base lift) :
      (@Realization.cons (1 : Rational) Unit (by decide) (fun _ => lift) base () []
        segment (.nil segment.product)).chain.crossings = segment.comparison.traversal.crossings := by
    dsimp only [Realization.chain, Chain.crossings, Segment.compared]
    exact (Int.add_zero _).trans (Path.Winding.Comparison.cast_crossings segment.comparison segment.edge_eq)
  exact (clause (segments.get entry)).trans
    ((Programme.actual entry).readings.1.symm.trans (source_crossings entry))

attribute [local irreducible] Programme.Cells.inputs

/-- The retained terminal view adopts only the exact cached original path index. -/
private def observedLasts : DependentVector fun entry : Fin 2 => Endpoint.Observation Anchors.canonical
    Anchors.canonicalFolds (Programme.Cells.inputs.get entry).original.terminal := .ofFn fun entry =>
  (lasts.get entry).cast
    (congrArg (fun original => original.terminal) (Programme.Cells.input_original entry)).symm

/-- The cached path-index transport preserves the complete supplied terminal fold pair. -/
private theorem observedLast_fold (entry : Fin 2) : (observedLasts.get entry).fold = (lasts.get entry).fold := by
  dsimp only [observedLasts]
  rewrite [DependentVector.ofFn_get]
  exact Endpoint.Observation.cast_fold _ _

/-- The canonical reading retains both old complete endpoint observations and the same independent native count. -/
public abbrev Reading (entry : Fin 2) := Endpoint.Reading (Programme.Cells.observed entry).summary.folds.1
  (firsts.get entry).fold.1 (lasts.get entry).fold.1 Anchors.canonicalFolds.1
  (Scans.scans.get (shifted.get entry)).traversal.crossings

/-- Cache the actual own-scanner canonical meaning on the same retained path, tables, Prefix and period banks. -/
private def readings : DependentVector fun entry : Fin 2 =>
    (CoherentNamed × GeometricApproximation) × Reading entry := .ofFn fun entry =>
  let actual := Programme.Cells.inputs.get entry
  let controller : Reading entry :=
    actual.observation.reading_ofFolds Anchors.canonical Anchors.canonicalFolds Anchors.canonicalOutput_original rfl
      Anchors.canonicalHeads Anchors.canonicalHead_original (firsts.get entry) (observedLasts.get entry)
      (Programme.Cells.observed entry).summary.folds.1 (firsts.get entry).fold.1 (lasts.get entry).fold.1
      (Scans.scans.get (shifted.get entry)).traversal.crossings rfl rfl
      (congrArg Prod.fst (observedLast_fold entry))
      (actual.observation.crossings_eq.trans
        ((congrArg (fun original => original.chain.crossings) (Programme.Cells.input_original entry)).trans
          (original_crossings entry)))
  ((Programme.Cells.observed entry).summary.folds, controller)

/-- The physical source reading retains its own saved programme output and both actual complete native anchors. -/
public abbrev SourceReading (entry : Fin 2) := Endpoint.Reading
  (Programme.originalObservation entry).output (firsts.get entry).fold.1 (lasts.get entry).fold.1
  Anchors.canonicalFolds.1 (Scans.scans.get (shifted.get entry)).traversal.crossings

/-- The exact first controller relates the same physical source output to its supplied radial whole fold. -/
public abbrev PhysicalReading (entry : Fin 2) := NamedEquivalent
  (Programme.originalObservation entry).output.name (Programme.Cells.observed entry).summary.folds.1.name

/-- Retain both complete input controllers beside their once-completed physical canonical composition. -/
public def sourceReadings : DependentVector fun entry : Fin 2 =>
    PhysicalReading entry × Reading entry × SourceReading entry := .ofFn fun entry =>
  let physical : PhysicalReading entry := Programme.Cells.physical_meaning entry
  let canonical : Reading entry := (readings.get entry).2
  ⟨physical, canonical, physical.trans canonical⟩

/-- Read the completed physical-side canonical controller without rebuilding a source, observer or controller. -/
@[expose] public def source_reading (entry : Fin 2) : SourceReading entry := (sourceReadings.get entry).2.2

end Jacobian.Boundary.SurfaceReference.NativeFrame.Sides.Radial.Period

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
