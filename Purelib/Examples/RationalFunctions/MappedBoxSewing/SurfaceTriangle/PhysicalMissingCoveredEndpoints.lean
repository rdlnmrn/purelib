module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.PhysicalBoundaryEntryReadings
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.PhysicalMissingCovered

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.PhysicalMissingFinalCorner

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.CurvesBoundaryWord

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawNormalized
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawCoveredCanonicalAnchors

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Physical
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Raw

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.ComponentSources
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Source
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Scans
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Endpoints

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference

import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Rat.Interval.Basic
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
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

section

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Jacobian.Boundary.SurfaceReference.Triangle.Physical.Missing

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order.Arithmetic (mul_pos_direct)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat (Interval)
open Purelib.Integration
open Jacobian.Boundary.PhysicalSources
open Purelib.Data.Rat.Geometric
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Data.List.OfFn.Basic
open Purelib.Data.List
open Purelib.Geometry.Plane (Point)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter

namespace Covered
namespace Endpoints

open Jacobian.Boundary.SurfaceReference
open Purelib.Riemann.Periods
open Traces.Sources.Chords
open Raw.Covered

/-- Every missing endpoint retains its complete original observation and its actual geometric controller. -/
@[expose] public def EndpointPair (phase : Direction (1 : Rational)) : Type 1 :=
  (actual : Endpoint.Observation Anchors.canonical Anchors.canonicalFolds phase) ×
    NamedEquivalent actual.fold.1.name (PeriodMatrix.geometricNamed actual.fold.2).name

/-- Actual side and corner incidence identifies the original saved northwest endpoint with this source phase. -/
private theorem northwest_phase : (NativeFrame.Scans.scans.get 1).traversal.terminal.direction =
    (scans.get 0).traversal.initial.direction :=
  (Physical.Perimeter.EntryReadings.side_phases 1).2.symm.trans
    ((Curves.Perimeter.Word.directions_meet 2).trans (scan_phases 0).1.symm)

/-- Adopt the complete original northwest endpoint, constructing only its missing standalone view and comparison.

The original prefix, programme, output head, raw folds and normalized
folds are retained. Its actual phase equation changes only the observation
index; the original quarter and period controllers pay the new view.
-/
private def northwest : EndpointPair (scans.get 0).traversal.initial.direction :=
  let old := NativeFrame.Endpoints.terminals.get 1
  let view := old.initial.program.geometric
  let prefixCompared := Program.Comparison.output_equivalent_geometric_ofObservations
    old.initial.program old.head view old.head_eq rfl
  let oldCompared := Endpoint.Observation.compared_ofHeadComparisons Anchors.canonical Anchors.canonicalFolds
    (NativeFrame.Scans.scans.get 1).traversal.terminal.direction old
    Anchors.canonicalHeads Anchors.canonicalHead_original CanonicalAnchors.quarterViews
    CanonicalAnchors.quarter_view (fun entry => CanonicalAnchors.quarterComparisons.get entry)
    view rfl prefixCompared ComponentSources.periodCompared
  let actual := old.cast northwest_phase
  let compared := Eq.mpr (congrArg (fun pair : CoherentNamed × GeometricApproximation =>
    NamedEquivalent pair.1.name (PeriodMatrix.geometricNamed pair.2).name)
      (Endpoint.Observation.cast_fold northwest_phase old)) oldCompared
  ⟨actual, compared⟩

/-- Complete only the genuinely missing southeast prefix from the same original canonical quarter caches. -/
private def southeast : EndpointPair (scans.get 1).traversal.initial.direction :=
  let initial := Endpoint.Prefix.ofDirection Anchors.canonical (scans.get 1).traversal.initial.direction
  let prefixObservation := RefinementProgram.Observation.prepare initial.program
  let raw := Endpoint.foldsOfObservations initial.quadrant Anchors.canonicalHeads prefixObservation.output
    CanonicalAnchors.quarterViews prefixObservation.geometric
  have rawOriginal : raw = Endpoint.folds Anchors.canonical initial.quadrant initial.program Anchors.canonicalHeads
      prefixObservation.output :=
    Endpoint.foldsOfObservations_eq Anchors.canonical initial.quadrant initial.program Anchors.canonicalHeads
      prefixObservation.output CanonicalAnchors.quarterViews prefixObservation.geometric
      CanonicalAnchors.quarter_view prefixObservation.geometric_original
  let normalized := Endpoint.ofFolds initial.quadrant initial.time raw Anchors.canonicalFolds
  have rawOutput := (congrArg Prod.fst rawOriginal).trans
    (Endpoint.folds_output Anchors.canonical initial.quadrant initial.program Anchors.canonicalHeads
      prefixObservation.output Anchors.canonicalHead_original prefixObservation.output_original)
  have rawGeometric := (congrArg Prod.snd rawOriginal).trans
    (Endpoint.folds_geometric Anchors.canonical initial.quadrant initial.program Anchors.canonicalHeads
      prefixObservation.output)
  let actual := Endpoint.Observation.ofCaches initial prefixObservation.output prefixObservation.output_original raw
    rawOutput rawGeometric normalized rfl
  have stored := Endpoint.Observation.ofCaches_readback initial prefixObservation.output
    prefixObservation.output_original raw rawOutput rawGeometric normalized rfl
  have prefixOriginal := prefixObservation.geometric_original.trans
    (congrArg (fun value => value.program.geometric) stored.1).symm
  have prefixCompared := Eq.mpr (congrArg (fun head : CoherentNamed =>
    NamedEquivalent head.name (PeriodMatrix.geometricNamed prefixObservation.geometric).name) stored.2.1)
      prefixObservation.comparison
  let compared := Endpoint.Observation.compared_ofHeadComparisons Anchors.canonical Anchors.canonicalFolds
    (scans.get 1).traversal.initial.direction actual Anchors.canonicalHeads Anchors.canonicalHead_original
    CanonicalAnchors.quarterViews CanonicalAnchors.quarter_view
    (fun entry => CanonicalAnchors.quarterComparisons.get entry)
    prefixObservation.geometric prefixOriginal prefixCompared
    ComponentSources.periodCompared
  ⟨actual, compared⟩

/-- The actual initial endpoints adopt northwest and construct only the missing southeast observation. -/
public def prepareAt (root : Fin 2) : EndpointPair (scans.get root).traversal.initial.direction :=
  Fin.cases northwest (fun last => Fin.cases southeast (fun empty => Fin.elim0 empty) last) root

/-- The northwest factory adopts the complete saved endpoint and its derived controller. -/
private theorem prepareAt_northwest : prepareAt 0 = northwest := by rfl

/-- The southeast factory keeps its single complete prefix, observation and folded-cache construction. -/
private theorem prepareAt_southeast : prepareAt 1 = southeast := by rfl

/-- Retain both actual endpoint observations and controllers once. -/
@[expose]
public def initial : DependentVector fun root : Fin 2 => EndpointPair (scans.get root).traversal.initial.direction :=
  .ofFn prepareAt

/-- Every saved endpoint keeps its complete original prefix/observation/fold constructor. -/
private theorem initial_original (root : Fin 2) : initial.get root = prepareAt root :=
  DependentVector.ofFn_get _ root

/-- The complete northwest observation keeps every original saved endpoint field at its true adopted phase. -/
private theorem initial_northwest : (initial.get 0).1 =
    (NativeFrame.Endpoints.terminals.get 1).cast northwest_phase := by
  change northwest.1 = _
  rfl

/-- Both northwest fold fields are the original saved pair, without a prefix or observation factory. -/
public theorem initial_northwest_fold : (initial.get 0).1.fold =
    (NativeFrame.Endpoints.terminals.get 1).fold :=
  (congrArg Endpoint.Observation.fold initial_northwest).trans (Endpoint.Observation.cast_fold _ _)

/-- The two actual independent physical comparisons meet at their original common endpoint phase. -/
public theorem meeting : (scans.get 0).traversal.terminal.direction =
    (scans.get 1).traversal.initial.direction :=
  (scan_phases 0).2.trans ((Curves.Perimeter.Word.directions_meet 3).trans (scan_phases 1).1.symm)

/-- The final diagonal endpoint is the original saved base-vertex diagonal phase through true physical incidence. -/
public theorem final_phase : (scans.get 1).traversal.terminal.direction =
    (Raw.Normalized.scans.get 2).traversal.initial.direction :=
  (scan_phases 1).2.trans ((Curves.Perimeter.Word.directions_meet 4).trans FinalCorner.phases.1)

/-- The first terminal adopts the next actual endpoint; the last adopts the old complete diagonal endpoint. -/
@[expose] public def terminal : DependentVector fun root : Fin 2 =>
    Endpoint.Observation Anchors.canonical Anchors.canonicalFolds (scans.get root).traversal.terminal.direction :=
  .cons ((initial.get 1).1.cast meeting.symm)
    (.cons ((CanonicalAnchors.observations.get 2).cast final_phase.symm) .nil)

/-- Both genuine terminal anchors keep their complete supplied original fold pairs. -/
public theorem terminal_folds :
    (terminal.get 0).fold = (initial.get 1).1.fold ∧
      (terminal.get 1).fold = (CanonicalAnchors.observations.get 2).fold :=
  ⟨Endpoint.Observation.cast_fold _ _, Endpoint.Observation.cast_fold _ _⟩

/-- Each terminal keeps the actual endpoint's geometric controller through its genuine phase transport. -/
public def terminalCompared (root : Fin 2) : NamedEquivalent (terminal.get root).fold.1.name
    (PeriodMatrix.geometricNamed (terminal.get root).fold.2).name := by
  refine Fin.cases ?_ (fun last => Fin.cases ?_ (fun empty => Fin.elim0 empty) last) root
  · exact Eq.mp (congrArg (fun pair : CoherentNamed × GeometricApproximation =>
      NamedEquivalent pair.1.name (PeriodMatrix.geometricNamed pair.2).name) terminal_folds.1.symm)
      (initial.get 1).2
  · exact Eq.mp (congrArg (fun pair : CoherentNamed × GeometricApproximation =>
      NamedEquivalent pair.1.name (PeriodMatrix.geometricNamed pair.2).name) terminal_folds.2.symm)
      (CanonicalAnchors.comparisons.get 2)

end Endpoints

end Covered

end Jacobian.Boundary.SurfaceReference.Triangle.Physical.Missing

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

end
