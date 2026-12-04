module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawNormalized

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Raw

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.ComponentSources

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Corner
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Core
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeScans

import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
public import Purelib.RationalFunctions.Curve.Turning
public import Purelib.Data.Rat.Interval.Basic
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Integration.Program.Comparison
public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Gram
public import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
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

namespace Jacobian.Boundary.SurfaceReference.Triangle
namespace Raw.Covered.CanonicalAnchors

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Riemann.Periods
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Rational
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Polynomial.Multivariate
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources.Chords
open Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.PhysicalSources
open Purelib.Algebra.Quadratic (Pair)

/-- The original chart Jacobian gives the same literal unit denominator on every saved corner. -/
private theorem denominator (position : Fin 3) (parameters : Canonical) :
    (corners.get position).source.denominator.eval
      (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)) = 1 := by
  have actual := (corners.get position).denominator_value parameters
  have entries := Jacobian.Corner.entry_denominators
    ((corners.get position).points.eval (⟨parameters.re, parameters.im⟩ : Point Rational))
  dsimp only at actual
  rewrite [entries.1, entries.2.1, entries.2.2.1, entries.2.2.2] at actual
  exact actual.trans (by decide)

/-- The whole raw polynomial reads its actual original affine base-frame ray chord at every parameter. -/
public theorem value (position : Fin 3) (time : Rational) :
    Path.value (Corners.preparations.get position).edge (1 : Rational) time =
      ⟨(Normalized.rayPoint position time).x, (Normalized.rayPoint position time).y⟩ := by
  have line : Affine.line (⟨0, 0⟩ : Canonical) (⟨0, 1⟩ - ⟨0, 0⟩) time = ⟨0, time⟩ := by
    apply Canonical.ext
    · change 0 + (time * (0 - 0) - 0 * (1 - 0)) = (0 : Rational)
      ring1
    · change 0 + (time * (1 - 0) + 0 * (0 - 0)) = time
      ring1
  have image := (corners.get position).initial_image baseMatrix rfl (slope_defined ⟨0, 0⟩) time
  rewrite [denominator position ⟨0, time⟩] at image
  have unit : (1 : Rational) ^ 2 = 1 := by decide
  rewrite [unit] at image
  change Grid.image _ _ ⟨0, time⟩ = Point.Vector.scale 1 (Normalized.rayPoint position time) at image
  rewrite [Point.Vector.scale_one] at image
  have actual := (Corners.value position time).trans
    ((congrArg (fun edge => Path.value edge (1 : Rational) time) (Normalized.restriction position)).trans
      (Grid.segment_value _ _ ⟨0, 0⟩ ⟨0, 1⟩ time))
  rewrite [line, image] at actual
  exact actual

/-- The signed raw vertices belong to the same original base-frame action, including the genuine diagonal. -/
private def vertices : VectorData (Pair Rational 1) 3 :=
  .cons ⟨1, 0⟩ (.cons ⟨0, 2⟩ (.cons ⟨-1, -2⟩ .nil))

/-- Both complete polynomial endpoints retain the original cyclic corner order. -/
private theorem endpoints (position : Fin 3) :
    Path.value (Corners.preparations.get position).edge (1 : Rational) 0 = vertices.get position ∧
      Path.value (Corners.preparations.get position).edge (1 : Rational) 1 =
        vertices.get (Corner.nextPosition position) := by
  refine Fin.cases ?_ (fun next => Fin.cases ?_ (fun last =>
    Fin.cases ?_ (fun empty => Fin.elim0 empty) last) next) position
  · change Path.value (Corners.preparations.get 0).edge (1 : Rational) 0 = vertices.get 0 ∧
      Path.value (Corners.preparations.get 0).edge (1 : Rational) 1 = vertices.get (Corner.nextPosition 0)
    constructor
    all_goals
      rewrite [value]
      dsimp only [Normalized.rayPoint]
      rewrite [show Corner.nextPosition (0 : Fin 3) = 1 by decide, ray_zero, ray_one, base_matrix_value]
      decide
  · change Path.value (Corners.preparations.get 1).edge (1 : Rational) 0 = vertices.get 1 ∧
      Path.value (Corners.preparations.get 1).edge (1 : Rational) 1 = vertices.get (Corner.nextPosition 1)
    constructor
    all_goals
      rewrite [value]
      dsimp only [Normalized.rayPoint]
      rewrite [show Corner.nextPosition (1 : Fin 3) = 2 by decide, ray_one, ray_two, base_matrix_value]
      decide
  · change Path.value (Corners.preparations.get 2).edge (1 : Rational) 0 = vertices.get 2 ∧
      Path.value (Corners.preparations.get 2).edge (1 : Rational) 1 = vertices.get (Corner.nextPosition 2)
    constructor
    all_goals
      rewrite [value]
      dsimp only [Normalized.rayPoint]
      rewrite [show Corner.nextPosition (2 : Fin 3) = 0 by decide, ray_two, ray_zero, base_matrix_value]
      decide

/-- Every initial sample retains the zero endpoint of the same saved source preparation. -/
public theorem initial_time (position : Fin 3) : (Normalized.scans.get position).interval.lower = 0 :=
  (Normalized.scans.get position).start_eq.trans (Corners.preparations.get position).edge_start

/-- Every terminal sample retains the unit endpoint of the same saved source preparation. -/
private theorem terminal_time (position : Fin 3) : (Normalized.scans.get position).interval.upper = 1 :=
  (Normalized.scans.get position).stop_eq.trans (Corners.preparations.get position).edge_stop

/-- The actual saved initial sample reads the corresponding original base-frame vertex. -/
private theorem initial_value (position : Fin 3) :
    Path.value (Corners.preparations.get position).edge 1 (Normalized.scans.get position).interval.lower =
      vertices.get position := by
  rewrite [initial_time]
  exact (endpoints position).1

/-- The actual saved terminal sample reads the next original base-frame vertex. -/
private theorem terminal_value (position : Fin 3) :
    Path.value (Corners.preparations.get position).edge 1 (Normalized.scans.get position).interval.upper =
      vertices.get (Corner.nextPosition position) := by
  rewrite [terminal_time]
  exact (endpoints position).2

/-- Adjacent original raw scans meet by genuine endpoint values in the retained positive-ray convention. -/
public theorem meeting (position : Fin 3) :
    (Normalized.scans.get position).traversal.terminal.direction =
      (Normalized.scans.get (Corner.nextPosition position)).traversal.initial.direction := by
  apply Path.Sample.direction_eq_of_positive_scale
    (Normalized.scans.get (Corner.nextPosition position)).traversal.initial
    (Normalized.scans.get position).traversal.terminal 1 (by decide)
  rewrite [terminal_value, initial_value]
  apply Pair.ext
  · change (vertices.get (Corner.nextPosition position)).re = 1 * _
    ring1
  · change (vertices.get (Corner.nextPosition position)).im = 1 * _
    ring1

/-- The old reference-line initial sample retains its actual original affine starting value. -/
private theorem reference_value (side : Fin 4) :
    Path.value (Relative.Scans.linePreparations.get side).edge (1 : Rational)
      (Relative.Scans.lineScans.get side).interval.lower = Relative.Scans.linePoint side 0 := by
  rewrite [congrArg Purelib.Data.Rat.Interval.Bounds.lower (Relative.Scans.line_scan_interval side)]
  exact (Relative.Scans.line_value side 0).trans (Relative.Scans.line_position side 0)

/-- The original east raw sample has exactly the phase of the already retained east canonical anchor. -/
public theorem east : (Relative.Scans.lineScans.get 0).traversal.initial.direction =
    (Normalized.scans.get 0).traversal.initial.direction := by
  symm
  apply Path.Sample.direction_eq_of_positive_scale (Relative.Scans.lineScans.get 0).traversal.initial
    (Normalized.scans.get 0).traversal.initial 1 (by decide)
  rewrite [initial_value, reference_value]
  decide

/-- The north raw sample is the actual positive factor two of the already retained north reference ray. -/
public theorem north : (Relative.Scans.lineScans.get 1).traversal.initial.direction =
    (Normalized.scans.get 1).traversal.initial.direction := by
  symm
  apply Path.Sample.direction_eq_of_positive_scale (Relative.Scans.lineScans.get 1).traversal.initial
    (Normalized.scans.get 1).traversal.initial 2 (by decide)
  rewrite [initial_value, reference_value]
  decide

/-- Each retained initial phase remains indexed by its original raw scan and source preparation. -/
@[expose] public def phase (root : Fin 3) := (Normalized.scans.get root).traversal.initial.direction

/-- Exact L1 normalized values retain the true non-axis diagonal rather than assigning a winding. -/
private def directionValues : VectorData (Pair Rational 1) 3 :=
  .cons ⟨1, 0⟩ (.cons ⟨0, 1⟩ (.cons ⟨-1 / 3, -2 / 3⟩ .nil))

/-- Actual original sample normalization gives each exact canonical endpoint coordinate. -/
private theorem phase_value (root : Fin 3) : (phase root).value = directionValues.get root := by
  have original := congrArg Direction.value (Normalized.scans.get root).traversal.initial.direction_eq
  change Direction.normalizedPair (Path.value (Corners.preparations.get root).edge 1
    (Normalized.scans.get root).interval.lower) = (phase root).value at original
  rewrite [initial_value] at original
  apply original.symm.trans
  have finite : ∀ index : Fin 3, Direction.normalizedPair (vertices.get index) = directionValues.get index := by
    decide
  exact finite root

/-- Canonical anchor types retain the same original source, period pair and true raw phase. -/
public abbrev Anchor (root : Fin 3) := Endpoint.Observation Anchors.canonical Anchors.canonicalFolds (phase root)

/-- Construct only the absent diagonal endpoint observation from its same saved original raw sample. -/
public def diagonal : Anchor 2 := Endpoint.Observation.prepare Anchors.canonical Anchors.canonicalFolds
  Anchors.canonicalHeads Anchors.canonicalHead_original (phase 2)

/-- The original east and north observations are adopted before the single missing diagonal endpoint. -/
@[expose] public def observations : DependentVector Anchor :=
  .cons ((Relative.Scans.firstAnchors.get 0).cast east)
    (.cons ((Relative.Scans.firstAnchors.get 1).cast north) (.cons diagonal .nil))

/-- The complete east endpoint is the same supplied old observation with only its proven phase index transported. -/
private theorem east_original : observations.get 0 = (Relative.Scans.firstAnchors.get 0).cast east := by rfl

/-- The complete north endpoint retains the same original prefix, programme, head and both fold caches. -/
private theorem north_original : observations.get 1 = (Relative.Scans.firstAnchors.get 1).cast north := by rfl

/-- The genuinely missing diagonal endpoint is built exactly once from its actual original phase. -/
private theorem diagonal_original : observations.get 2 = Endpoint.Observation.prepare Anchors.canonical
    Anchors.canonicalFolds Anchors.canonicalHeads Anchors.canonicalHead_original (phase 2) := by rfl

/-- The adopted east fold returns the original old pair, including the original geometric view. -/
public theorem east_fold : (observations.get 0).fold = (Relative.Scans.firstAnchors.get 0).fold :=
  (congrArg Endpoint.Observation.fold east_original).trans (Endpoint.Observation.cast_fold _ _)

/-- The adopted north fold returns the complete original old pair without recomputing its prefix head. -/
private theorem north_fold : (observations.get 1).fold = (Relative.Scans.firstAnchors.get 1).fold :=
  (congrArg Endpoint.Observation.fold north_original).trans (Endpoint.Observation.cast_fold _ _)

/-- Every terminal anchor adopts the next saved endpoint through actual original sample incidence. -/
@[expose] public def terminal (root : Fin 3) : Endpoint.Observation Anchors.canonical Anchors.canonicalFolds
    (Normalized.scans.get root).traversal.terminal.direction :=
  (observations.get (Corner.nextPosition root)).cast (meeting root).symm

/-- Terminal endpoint selection preserves the complete actual next observation and the true reversed index equality. -/
private theorem terminal_original (root : Fin 3) : terminal root =
    (observations.get (Corner.nextPosition root)).cast (meeting root).symm := by rfl

/-- Both terminal fold fields are the original next endpoint folds, with no additional prefix or output construction. -/
public theorem terminal_fold (root : Fin 3) :
    (terminal root).fold = (observations.get (Corner.nextPosition root)).fold :=
  Endpoint.Observation.cast_fold _ _

/-- Cache the genuinely missing geometric views of the four original canonical quarter programmes once. -/
@[expose] public def quarterViews : VectorData GeometricApproximation 4 :=
  vectorOfFn fun entry => (Anchors.canonical.programs entry).geometric

/-- Every quarter view retains its original shared canonical programme owner. -/
public theorem quarter_view (entry : Fin 4) : quarterViews entry = (Anchors.canonical.programs entry).geometric :=
  vectorOfFn_apply _ entry

/-- Complete only the absent controllers on the already saved canonical quarter heads and cached geometric views. -/
@[expose] public def quarterComparisons : DependentVector fun entry : Fin 4 =>
    NamedEquivalent (Anchors.canonicalHeads entry).name (PeriodMatrix.geometricNamed (quarterViews entry)).name :=
  .ofFn fun entry => Comparison.output_equivalent_geometric_ofObservations (Anchors.canonical.programs entry)
    (Anchors.canonicalHeads entry) (quarterViews entry) (Anchors.canonicalHead_original entry) (quarter_view entry)

/-- Every missing quarter controller retains the exact supplied saved head and same cached geometric view. -/
private theorem quarter_comparison (entry : Fin 4) : quarterComparisons.get entry =
    Comparison.output_equivalent_geometric_ofObservations (Anchors.canonical.programs entry)
      (Anchors.canonicalHeads entry) (quarterViews entry) (Anchors.canonicalHead_original entry)
      (quarter_view entry) := DependentVector.ofFn_get _ entry

/-- Only north and diagonal need separately retained prefix geometric views; east keeps its old complete controller. -/
private def prefixViews : VectorData GeometricApproximation 2 := vectorOfFn fun index =>
  (observations.get index.succ).initial.program.geometric

/-- Every prefix view belongs to the actual retained old-north or new-diagonal programme. -/
private theorem prefix_view (index : Fin 2) : prefixViews index =
    (observations.get index.succ).initial.program.geometric := vectorOfFn_apply _ index

/-- Complete each genuinely missing prefix controller on its same saved original head once. -/
private def prefixComparisons : DependentVector fun index : Fin 2 =>
    NamedEquivalent (observations.get index.succ).head.name (PeriodMatrix.geometricNamed (prefixViews index)).name :=
  .ofFn fun index => Comparison.output_equivalent_geometric_ofObservations
    (observations.get index.succ).initial.program (observations.get index.succ).head (prefixViews index)
    (observations.get index.succ).head_eq (prefix_view index)

/-- The complete prefix controller retains its original head, geometric view and programme provenance. -/
private theorem prefix_comparison (index : Fin 2) : prefixComparisons.get index =
    Comparison.output_equivalent_geometric_ofObservations (observations.get index.succ).initial.program
      (observations.get index.succ).head (prefixViews index) (observations.get index.succ).head_eq
      (prefix_view index) := DependentVector.ofFn_get _ index

/-- Endpoint comparison types retain the two original fold fields without a scalar integral premise. -/
@[expose] public def Compared (root : Fin 3) := NamedEquivalent (observations.get root).fold.1.name
  (PeriodMatrix.geometricNamed (observations.get root).fold.2).name

/-- Adopt the old east controller or compare the two actual missing endpoint folds through retained head factors. -/
public def compareAt (root : Fin 3) : Compared root := by
  refine Fin.cases ?_ (fun index => ?_) root
  · exact Eq.mp (congrArg (fun pair : CoherentNamed × GeometricApproximation =>
      NamedEquivalent pair.1.name (PeriodMatrix.geometricNamed pair.2).name) east_fold.symm)
        ComponentSources.relativeAnchorCompared
  · exact Endpoint.Observation.compared_ofHeadComparisons Anchors.canonical Anchors.canonicalFolds
      (phase index.succ) (observations.get index.succ) Anchors.canonicalHeads Anchors.canonicalHead_original
      quarterViews quarter_view (fun entry => quarterComparisons.get entry) (prefixViews index)
      (prefix_view index) (prefixComparisons.get index) ComponentSources.periodCompared

/-- Retain the completed endpoint comparisons once, preserving the original period and east-controller pointers. -/
@[expose] public def comparisons : DependentVector Compared := .ofFn compareAt

/-- Every retained comparison keeps its exact head-factor composition and original endpoint owner. -/
private theorem comparison_original (root : Fin 3) : comparisons.get root = compareAt root :=
  DependentVector.ofFn_get _ root

/-- The actual diagonal prefix selects the third canonical quadrant from its true negative coordinate pair. -/
private theorem diagonal_quadrant : (observations.get 2).initial.quadrant = 2 := by
  have actual := (observations.get 2).initial.quadrant_eq
  rewrite [phase_value] at actual
  exact actual.trans (by decide)

/-- The original diagonal endpoint has the genuine canonical side parameter two thirds. -/
private theorem diagonal_time : (observations.get 2).initial.time = 2 / 3 := by
  have actual := (observations.get 2).initial.time_eq
  rewrite [diagonal_quadrant, phase_value] at actual
  exact actual.trans (by decide)

end Raw.Covered.CanonicalAnchors

end Jacobian.Boundary.SurfaceReference.Triangle

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
