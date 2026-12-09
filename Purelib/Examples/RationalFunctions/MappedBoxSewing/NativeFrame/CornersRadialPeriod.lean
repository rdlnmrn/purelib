module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.BoundaryWord
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersCore
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersSeams
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersRadialCore
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersRadialProgramme
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersRadialProgrammeCells
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersRadialWhole

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Source
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Scans
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Endpoints

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeCornersOutput

import Purelib.Approximation.Gaussian.Coherent.Additive
public import Purelib.Geometry.Rational.Polygon.Turning.Realization
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source.Observation
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
public import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Data.Rat.Interval.Basic
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source
public import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Bounds.Horner
import Purelib.Integration.Program.Gaussian.Rational.Affine
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
public import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Gaussian.Basic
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
namespace Jacobian.Boundary.SurfaceReference.NativeFrame.Corners.Radial.Period

open Purelib.Data.Rat (Interval)

/-- Each original raw corner sample keeps its normalization of the same whole native curve point. -/
public theorem sample_value (side : Fin 4) (time : Rational)
    (sample : Path.Sample (Radial.prepared side).edge 1 time) :
    sample.direction.value = Direction.normalizedPair
      (⟨((Corners.curves.get side).point time).re, ((Corners.curves.get side).point time).im⟩ : Pair Rational 1) := by
  have actual := (congrArg Direction.value sample.direction_eq).symm.trans
    ((Radial.prepared side).normalized_sample 1 time sample (Line.segment_defined _ _ time))
  have physical : (Radial.prepared side).position 1 time =
      (⟨((Corners.curves.get side).point time).re, ((Corners.curves.get side).point time).im⟩ : Pair Rational 1) := by
    have same := congrArg (fun curve : RationalCurve => curve.point time) (Radial.curve_original side)
    apply Pair.ext
    · exact (congrArg Canonical.re same).symm
    · exact (congrArg Canonical.im same).symm
  exact actual.trans (congrArg Direction.normalizedPair physical)

/-- The first actual raw sample is the retained complete native side's genuine terminal direction. -/
public theorem first_phase (side : Fin 4) : initial side =
    (Scans.scans.get side).traversal.terminal.direction := by
  apply (initial_original side).trans
  apply Direction.ext
  have actual := sample_value side (scans.get side).interval.lower (scans.get side).traversal.initial
  have time := congrArg Interval.Bounds.lower (scan_interval side)
  have point := congrArg (fun time : Rational => Direction.normalizedPair
    (⟨((Corners.curves.get side).point time).re, ((Corners.curves.get side).point time).im⟩ : Pair Rational 1)) time
  exact actual.trans (point.trans (Seams.corner_initial side))

/-- Reuse the same preceding native terminal tuple under only the actual point-derived corner phase. -/
@[expose] public def firsts : DependentVector fun side : Fin 4 => Endpoint.Observation
    Anchors.canonical Anchors.canonicalFolds (initial side) :=
  .ofFn fun side => (Endpoints.terminals.get side).cast (first_phase side).symm

/-- Every such corner input preserves both complete original endpoint folds. -/
public theorem first_fold (side : Fin 4) : (firsts.get side).fold = (Endpoints.terminals.get side).fold := by
  dsimp only [firsts]
  rewrite [DependentVector.ofFn_get]
  exact Endpoint.Observation.cast_fold _ _

/-- The second shifted corner's retained terminal sample meets the true next side in the same native face. -/
public theorem second_last : (scans.get 2).traversal.terminal.direction =
    (Scans.scans.get 3).traversal.initial.direction := by
  apply Direction.ext
  have actual := sample_value 2 (scans.get 2).interval.upper (scans.get 2).traversal.terminal
  have time := congrArg Interval.Bounds.upper (scan_interval 2)
  have point := congrArg (fun time : Rational => Direction.normalizedPair
    (⟨((Corners.curves.get 2).point time).re, ((Corners.curves.get 2).point time).im⟩ : Pair Rational 1)) time
  exact actual.trans (point.trans (Seams.same_face_terminal 2 (.inr rfl)))

/-- The final shifted corner meets the exact retained east-forward seam source at its actual input ray. -/
public theorem third_last : (scans.get 3).traversal.terminal.direction = BoundaryWord.middle := by
  apply Direction.ext
  have actual := sample_value 3 (scans.get 3).interval.upper (scans.get 3).traversal.terminal
  have time := congrArg Interval.Bounds.upper (scan_interval 3)
  have point := congrArg (fun time : Rational => Direction.normalizedPair
    (⟨((Corners.curves.get 3).point time).re, ((Corners.curves.get 3).point time).im⟩ : Pair Rational 1)) time
  exact actual.trans (point.trans Seams.east_corner_endpoint)

/-- The original shifted single-segment realization ends at its same independent raw terminal sample. -/
public theorem terminal_phase (entry : Fin 2) : (Programme.Cells.original entry).terminal =
    (scans.get (Programme.shifted.get entry)).traversal.terminal.direction :=
  product_original (Programme.shifted.get entry)

/-- The complete terminal anchor family keeps the same original shifted realization as its phase index. -/
public abbrev Last (entry : Fin 2) := Endpoint.Observation
  Anchors.canonical Anchors.canonicalFolds
    (Programme.Cells.original entry).terminal

/-- The second corner adopts the true next-side initial tuple without rebuilding any Prefix or fold. -/
@[expose] public def secondAnchor : Last 0 :=
  (Endpoints.initials.get 3).cast ((terminal_phase 0).trans second_last).symm

/-- The final corner adopts the complete original east-forward seam input anchor. -/
@[expose] public def thirdAnchor : Last 1 :=
  BoundaryWord.middleAnchor.cast ((terminal_phase 1).trans third_last).symm

/-- Retain only erased phase views of the two same existing complete endpoint observations. -/
@[expose] public def lasts : DependentVector Last := .cons secondAnchor (.cons thirdAnchor .nil)

/-- Genuine normalization reads the second shifted corner's own independent signed raw scan count. -/
private theorem second_crossings : (Programme.actual 0).comparison.traversal.crossings =
    (scans.get 2).traversal.crossings :=
  Segment.Sources.crossings_eq (scans.get 2) (segments.get 2) (Programme.actual 0)

/-- Genuine normalization reads the final shifted corner's own independent signed raw scan count. -/
private theorem third_crossings : (Programme.actual 1).comparison.traversal.crossings =
    (scans.get 3).traversal.crossings :=
  Segment.Sources.crossings_eq (scans.get 3) (segments.get 3) (Programme.actual 1)

/-- The supplied shifted source rows retain the same two original independent scanner integers. -/
private theorem source_crossings (entry : Fin 2) : (Programme.actual entry).comparison.traversal.crossings =
    (scans.get (Programme.shifted.get entry)).traversal.crossings := by
  have cases : ∀ selected : Fin 2, selected = 0 ∨ selected = 1 := by decide
  rcases cases entry with rfl | rfl
  · exact second_crossings
  · exact third_crossings

/-- The original single-segment realization retains that same raw corner integer through its full source scan. -/
public theorem original_crossings (entry : Fin 2) : (Programme.Cells.original entry).chain.crossings =
    (scans.get (Programme.shifted.get entry)).traversal.crossings := by
  have clause {base : Direction (1 : Rational)} {lift : Lifted (1 : Rational)}
      (segment : Segment base lift) :
      (@Realization.cons (1 : Rational) Unit (by decide) (fun _ => lift) base () []
        segment (.nil segment.product)).chain.crossings = segment.comparison.traversal.crossings := by
    dsimp only [Realization.chain, Chain.crossings, Segment.compared]
    exact (Int.add_zero _).trans (Path.Winding.Comparison.cast_crossings segment.comparison segment.edge_eq)
  exact (clause (segments.get (Programme.shifted.get entry))).trans
    ((Programme.actual entry).readings.1.symm.trans (source_crossings entry))

attribute [local irreducible] Programme.Cells.observations

set_option genInjectivity false in
/-- The same original path, source spine and completed observation form one exact dependent cache structure. -/
public structure Input (entry : Fin 2) where
  /-- The retained original one-segment turning realization. -/
  original : Realization (by decide : (0 : Rational) < 1)
    (fun _ : Unit => turn (Programme.shifted.get entry)) (initial (Programme.shifted.get entry)) [()]
  /-- The retained source spine over that realization. -/
  source : Realization.Sources original
  /-- The retained completed radial observation over that realization and source spine. -/
  observation : Realization.Sources.Observation original source 1 rfl

/-- Retain the missing path/spine wrappers once beside the same completed fourteen-table pointer. -/
@[expose] public def inputs : DependentVector Input := .ofFn fun entry =>
  ⟨Programme.Cells.original entry, Programme.Cells.sourceSpine entry, Programme.Cells.observed entry⟩

/-- The retained path is the exact original one-segment constructor over the same normalized segment. -/
public theorem input_original (entry : Fin 2) : (inputs.get entry).original = Programme.Cells.original entry :=
  congrArg (fun actual : Input entry => actual.original) (DependentVector.ofFn_get _ entry)

/-- Read both complete supplied folds at the exact retained dependent observation owner. -/
private def inputFolds (entry : Fin 2) (actual : Input entry) := actual.observation.summary.folds

/-- Both retained whole folds remain those of the complete same original fourteen-table observation. -/
private theorem input_folds (entry : Fin 2) : inputFolds entry (inputs.get entry) =
    (Programme.Cells.observed entry).summary.folds :=
  congrArg (inputFolds entry) (DependentVector.ofFn_get _ entry)

/-- The same complete terminal tuple adopts only the exact retained path index. -/
private def observedLasts : DependentVector fun entry : Fin 2 => Endpoint.Observation
    Anchors.canonical Anchors.canonicalFolds (inputs.get entry).original.terminal := .ofFn fun entry =>
  (lasts.get entry).cast (congrArg (fun actual => actual.terminal) (input_original entry)).symm

/-- The retained terminal-path view keeps both complete original endpoint folds. -/
private theorem observedLast_fold (entry : Fin 2) : (observedLasts.get entry).fold = (lasts.get entry).fold := by
  dsimp only [observedLasts]
  rewrite [DependentVector.ofFn_get]
  exact Endpoint.Observation.cast_fold _ _

/-- The canonical reading keeps both actual complete anchors and the same original independent shifted count. -/
private abbrev Reading (entry : Fin 2) := Endpoint.Reading (Programme.Cells.observed entry).summary.folds.1
  (firsts.get (Programme.shifted.get entry)).fold.1 (lasts.get entry).fold.1
  Anchors.canonicalFolds.1 (scans.get (Programme.shifted.get entry)).traversal.crossings

/-- Cache the genuine canonical controller over the same already completed radial tables and period observations. -/
private def readings : DependentVector Reading := .ofFn fun entry =>
  let actual := inputs.get entry
  actual.observation.reading_ofFolds Anchors.canonical
    Anchors.canonicalFolds Anchors.canonicalOutput_original rfl
    Anchors.canonicalHeads Anchors.canonicalHead_original
    (firsts.get (Programme.shifted.get entry)) (observedLasts.get entry)
    (Programme.Cells.observed entry).summary.folds.1
    (firsts.get (Programme.shifted.get entry)).fold.1 (lasts.get entry).fold.1
    (scans.get (Programme.shifted.get entry)).traversal.crossings
    (congrArg Prod.fst (input_folds entry)) rfl (congrArg Prod.fst (observedLast_fold entry))
    (actual.observation.crossings_eq.trans
      ((congrArg (fun original => original.chain.crossings) (input_original entry)).trans (original_crossings entry)))

/-- Each complete physical source reading keeps its original observation and the two actual existing endpoint folds. -/
public abbrev SourceReading (entry : Fin 2) := Endpoint.Reading
  (Programme.originalObservation entry).output (firsts.get (Programme.shifted.get entry)).fold.1
  (lasts.get entry).fold.1 Anchors.canonicalFolds.1
  (scans.get (Programme.shifted.get entry)).traversal.crossings

/-- Complete both genuine physical source readings once by reusing the same retained whole-to-radial controllers. -/
public def sourceReadings : DependentVector SourceReading :=
  .cons ((Whole.meaning 2).trans (readings.get 0))
    (.cons ((Whole.meaning 3).trans (readings.get 1)) .nil)

/-- Read the completed physical-corner canonical controller without constructing any new observation or programme. -/
@[expose] public def source_reading (entry : Fin 2) : SourceReading entry := sourceReadings.get entry

end Jacobian.Boundary.SurfaceReference.NativeFrame.Corners.Radial.Period

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
