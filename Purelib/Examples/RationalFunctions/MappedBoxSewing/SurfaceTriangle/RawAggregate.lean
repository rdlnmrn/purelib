module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawNormalized
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawCoveredCanonicalAnchors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawCoveredCanonicalReading

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Raw

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.Triangle
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Calibration

import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Core
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference

import Purelib.Data.Int.Arithmetic
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.Data.Rat.Interval.Basic
import Purelib.Topology.Chain.PathBoundary
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Bounds.Horner
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Data.List.Path
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.Data.List.Fold
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
public import Purelib.Approximation.Gaussian.Equivalence

open Purelib.Data.Rat.Geometric.QuarterRadius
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
namespace Raw.Aggregate

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Topology.Chain
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
open Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources.Chords

/-- Read the same original six forward raw comparisons, without materializing another scan bank. -/
private def scan (index : Fin 6) := (whole.get index).comparisons.get 3

/-- Every coefficient is the original raw scanner's retained signed cut-crossing count. -/
private def count (index : Fin 6) := (scan index).traversal.crossings

/-- Original side/corner occurrence codes identify their actual retained starting ray. -/
private def first (index : Fin 6) : Fin 3 := (JacobianTriangle.order index).2

/-- Only an original corner advances to the next original ray; an original side keeps its same ray. -/
private def last (index : Fin 6) : Fin 3 :=
  if (JacobianTriangle.order index).1 then Corner.nextPosition (first index) else first index

/-- The same cached canonical endpoint fold is read at every actual incidence occurrence. -/
private def anchor (position : Fin 3) := (Covered.CanonicalAnchors.observations.get position).fold.1

/-- Actual whole-side clearing preserves the same saved corner-start ray at every original time. -/
private theorem side_scaled (position : Fin 3) (time : Rational) :
    Path.value ((Sides.wholeSides.get position).edges 3) (1 : Rational) time =
      Pair.scale (Sides.square position time)
        (Path.value (Corners.preparations.get position).edge 1 (Normalized.scans.get position).interval.lower) := by
  rewrite [Covered.CanonicalAnchors.initial_time, Covered.CanonicalAnchors.value, Sides.value]
  apply Pair.ext <;> dsimp only [Pair.scale, Normalized.rayPoint] <;> ring1

/-- Both actual saved side samples have the original canonical anchor phase by genuine positive whole-ray geometry. -/
private theorem side_direction (position : Fin 3) (time : Rational)
    (sample : Path.Sample ((Sides.wholeSides.get position).edges 3) (1 : Rational) time) :
    sample.direction = Covered.CanonicalAnchors.phase position :=
  Path.Sample.direction_eq_of_positive_scale (Normalized.scans.get position).traversal.initial sample
    (Sides.square position time) (Sides.square_positive position time) (side_scaled position time)

/-- Genuine whole-ray geometry reads zero from the same independently computed side crossings. -/
private theorem side_count (position : Fin 3) :
    ((Sides.wholeSides.get position).comparisons.get 3).traversal.crossings = 0 :=
  ((Sides.wholeSides.get position).comparisons.get 3).crossings_of_positive_ray
    (Path.value (Corners.preparations.get position).edge 1 (Normalized.scans.get position).interval.lower)
    (Sides.square position) (fun time _ => Sides.square_positive position time)
    (fun time _ => side_scaled position time)

/-- The original complete edge cast retains the same raw-corner initial sample direction. -/
private theorem corner_initial (position : Fin 3) : (scan (Corners.codes.get position)).traversal.initial.direction =
    Covered.CanonicalAnchors.phase position := by
  have actual := congrArg (fun comparison => comparison.traversal.initial.direction) (Normalized.scan_original position)
  exact (actual.trans (Path.Winding.Comparison.cast_initial_direction _ _)).symm

/-- The original raw corner terminal phase is the next actual saved starting ray. -/
private theorem corner_terminal (position : Fin 3) : (scan (Corners.codes.get position)).traversal.terminal.direction =
    Covered.CanonicalAnchors.phase (Corner.nextPosition position) := by
  have actual := congrArg (fun comparison => comparison.traversal.terminal.direction)
    (Normalized.scan_original position)
  exact (actual.trans (Path.Winding.Comparison.cast_terminal_direction _ _)).symm.trans
    (Covered.CanonicalAnchors.meeting position)

/-- The same original corner edge cast keeps its full independently computed crossing count. -/
private theorem corner_count (position : Fin 3) :
    (Normalized.scans.get position).traversal.crossings = count (Corners.codes.get position) :=
  (congrArg (fun comparison => comparison.traversal.crossings) (Normalized.scan_original position)).trans
    (Path.Winding.Comparison.cast_crossings _ _)

/-- All six actual initial samples read the corresponding original cached anchor phase. -/
private theorem initial_phase (index : Fin 6) : (scan index).traversal.initial.direction =
    Covered.CanonicalAnchors.phase (first index) := by
  refine Fin.cases ?_ (fun second => Fin.cases ?_ (fun third => Fin.cases ?_
    (fun fourth => Fin.cases ?_ (fun fifth => Fin.cases ?_
      (fun sixth => Fin.cases ?_ (fun empty => Fin.elim0 empty) sixth) fifth) fourth) third) second) index
  · exact side_direction 0 _ ((Sides.wholeSides.get 0).comparisons.get 3).traversal.initial
  · exact corner_initial 0
  · exact side_direction 1 _ ((Sides.wholeSides.get 1).comparisons.get 3).traversal.initial
  · exact corner_initial 1
  · exact side_direction 2 _ ((Sides.wholeSides.get 2).comparisons.get 3).traversal.initial
  · exact corner_initial 2

/-- All six actual terminal samples read their genuine original side/corner terminal anchor phase. -/
private theorem terminal_phase (index : Fin 6) : (scan index).traversal.terminal.direction =
    Covered.CanonicalAnchors.phase (last index) := by
  refine Fin.cases ?_ (fun second => Fin.cases ?_ (fun third => Fin.cases ?_
    (fun fourth => Fin.cases ?_ (fun fifth => Fin.cases ?_
      (fun sixth => Fin.cases ?_ (fun empty => Fin.elim0 empty) sixth) fifth) fourth) third) second) index
  · exact side_direction 0 _ ((Sides.wholeSides.get 0).comparisons.get 3).traversal.terminal
  · exact corner_terminal 0
  · exact side_direction 1 _ ((Sides.wholeSides.get 1).comparisons.get 3).traversal.terminal
  · exact corner_terminal 1
  · exact side_direction 2 _ ((Sides.wholeSides.get 2).comparisons.get 3).traversal.terminal
  · exact corner_terminal 2

/-- Original occurrence incidence identifies the actual adjacent retained raw samples. -/
private theorem next_direction (index : Fin 6) :
    (scan (JacobianTriangle.successor index)).traversal.initial.direction = (scan index).traversal.terminal.direction :=
  (initial_phase _).trans ((congrArg Covered.CanonicalAnchors.phase
    ((by decide : ∀ index : Fin 6, first (JacobianTriangle.successor index) = last index) index)).trans
      (terminal_phase index).symm)

/-- The six original raw comparison endpoints form the actual closed direction path in their original order. -/
private theorem sample_path : PathBoundary.PathEndpoints
    (fun index : Fin 6 => (scan index).traversal.initial.direction)
    (fun index : Fin 6 => (scan index).traversal.terminal.direction) JacobianTriangle.word
    (scan 0).traversal.initial.direction (scan 0).traversal.initial.direction := by
  have adjacent (index : Fin 5) : (scan index.castSucc).traversal.terminal.direction =
      (scan index.succ).traversal.initial.direction := by
    have next : JacobianTriangle.successor index.castSucc = index.succ :=
      (by decide : ∀ index : Fin 5, JacobianTriangle.successor index.castSucc = index.succ) index
    exact (next_direction index.castSucc).symm.trans
      (congrArg (fun entry => (scan entry).traversal.initial.direction) next)
  exact (PathBoundary.pathEndpoints_ofFn
    (fun index : Fin 6 => (scan index).traversal.initial.direction)
    (fun index : Fin 6 => (scan index).traversal.terminal.direction) (fun index => index) adjacent).castFinish
      (next_direction 5).symm

/-- The independent original SurfaceReference calibration reads this same retained raw six-turn word. -/
private theorem raw_turn : Lifted.sum (by decide : (0 : Rational) < 1)
    (fun index => (scan index).traversal.turn) JacobianTriangle.word = Lifted.fullTurn (by decide) := by
  apply (Lifted.sum_congr (by decide) JacobianTriangle.word _
    (fun index => ((compared.get index).get 3).traversal.turn) (by
      intro index _
      rewrite [retained_comparisons]
      rfl)).trans
  exact Calibration.reference_turn

/-- Actual closed endpoint incidence derives total crossing one; individual lifted windings are not summed. -/
private theorem crossings : (JacobianTriangle.word.map count).foldl Int.add 0 = 1 := by
  have telescoped := Path.Winding.Comparison.sum_initial_compose_turn scan (by decide)
    JacobianTriangle.word sample_path
  have turns := Lifted.compose_left_cancel _ _ _ telescoped
  exact congrArg Lifted.winding (turns.symm.trans raw_turn)

/-- The same six original raw polynomial indices retain their factor-four normalization. -/
private theorem raw_total :
    (JacobianTriangle.word.map (fun index => ((whole.get index).edges 3).doubledWinding)).foldl Int.add 0 = 4 :=
  (Path.Winding.Comparison.closed_sum_raw scan JacobianTriangle.word sample_path).trans
    (congrArg (fun count : Int => 4 * count) crossings)

/-- Genuine same-edge jet identities admit the saved stationary programme to the actual zero coefficient. -/
public theorem side_admitted : Sides.program.Admits (fun _ => (0 : Canonical)) :=
  (Sides.admitted 0).congr (fun time lower upper => by
    apply Canonical.ext
    · exact Sides.coefficient_zero 0 time lower upper
    · rfl)

/-- The only new constant geometric view is retained once beside the original saved stationary observer. -/
@[expose] public def zeroView := GeometricApproximation.exact (0 : Canonical)

/-- Pay only the missing genuine zero-source relation using the original complete stationary observation controller. -/
@[expose]
public def sideZero : NamedEquivalent Sides.observation.output.name (CoherentNamed.Coherence.exact 0).name := by
  have samples (stage : Nat) : Purelib.Data.Gaussian.Norm.Basic.normSq
      (Sides.observation.geometric.sample stage - zeroView.sample stage) ≤
      quarterRadius (4 * Sides.program.errorScale) stage := by
    dsimp only [zeroView]
    rewrite [Sides.observation.geometric_original, GeometricApproximation.exact_sample]
    exact side_admitted.constant_sample_le 0 stage
  let paid := Program.Comparison.geometricNamed_equivalent_of_samples_close
    Sides.observation.geometric zeroView (4 * Sides.program.errorScale)
    (Arithmetic.mul_nonneg_direct (by decide) Sides.program.errorScale_nonneg) samples
  exact Sides.observation.comparison.trans (paid.trans (geometricExact_equivalent_exact 0))

/-- Read the actual saved source head at its original six-occurrence bank index. -/
private def head (index : Fin 6) := (Perimeter.observations.get index).output

/-- Side reading types retain the original stationary head, actual anchor and independently computed original count. -/
private def SideReading (position : Fin 3) := Endpoint.Reading Sides.observation.output
  (anchor position) (anchor position) Anchors.canonicalFolds.1
    ((Sides.wholeSides.get position).comparisons.get 3).traversal.crossings

/-- The actual zero coefficient comparison gives a same-anchor reading through the original empty operation. -/
private def sideAt (position : Fin 3) : SideReading position :=
  Eq.mp (congrArg (fun actual => Endpoint.Reading Sides.observation.output
    (anchor position) (anchor position) Anchors.canonicalFolds.1 actual) (side_count position).symm)
      (sideZero.trans (Endpoint.Reading.empty (anchor position) Anchors.canonicalFolds.1))

/-- Retain only the three missing side-anchor arithmetic factors; the stationary observer/controller remains shared. -/
private def sideReadings : DependentVector SideReading := .ofFn sideAt

/-- Original corner reading types retain both actual adjacent anchors and the original raw-side comparison count. -/
private def CornerReading (position : Fin 3) := Endpoint.Reading (Corners.observations.get position).output
  (anchor position) (anchor (Corner.nextPosition position)) Anchors.canonicalFolds.1
    (count (Corners.codes.get position))

/-- Adopt the same paid corner relation through only its true terminal fold and original scan-count equations. -/
private def cornerAt (position : Fin 3) : CornerReading position :=
  Eq.mp (congrArg₂ (fun endpoint actual => Endpoint.Reading (Corners.observations.get position).output
    (anchor position) endpoint Anchors.canonicalFolds.1 actual)
    (congrArg Prod.fst (Covered.CanonicalAnchors.terminal_fold position)) (corner_count position))
      (Covered.CanonicalReading.sourceReadings.get position)

/-- Retain the three original corner factors as proof-index views, without recomputing their comparisons. -/
private def cornerReadings : DependentVector CornerReading := .ofFn cornerAt

/-- Actual local reading types retain their original complete six-entry observation bank and both incidence anchors. -/
private def Reading (index : Fin 6) := Endpoint.Reading (head index) (anchor (first index)) (anchor (last index))
  Anchors.canonicalFolds.1 (count index)

/-- Select the original retained side or corner factor at every original boundary occurrence. -/
private def readAt (index : Fin 6) : Reading index := by
  refine Fin.cases ?_ (fun second => Fin.cases ?_ (fun third => Fin.cases ?_
    (fun fourth => Fin.cases ?_ (fun fifth => Fin.cases ?_
      (fun sixth => Fin.cases ?_ (fun empty => Fin.elim0 empty) sixth) fifth) fourth) third) second) index
  · exact sideReadings.get 0
  · exact cornerReadings.get 0
  · exact sideReadings.get 1
  · exact cornerReadings.get 1
  · exact sideReadings.get 2
  · exact cornerReadings.get 2

/-- Retain the complete six original local source readings before the whole-word consumer. -/
private def readings : DependentVector Reading := .ofFn readAt

/-- Each original local factor keeps its exact supplied-reading selection equation. -/
private theorem reading_original (index : Fin 6) : readings.get index = readAt index :=
  DependentVector.ofFn_get _ index

/-- A source endpoint step retains its original boundary occurrence and actual incidence index equations. -/
private abbrev Step (start finish : Fin 3) := { index : Fin 6 // first index = start ∧ last index = finish }

/-- The actual six source occurrences follow their original side/corner order and close at the same cached anchor. -/
private def path : Purelib.Data.List.Path Step (fun _ => True) (0 : Fin 3) [0, 1, 1, 2, 2, 0] :=
  .cons ⟨0, rfl, rfl⟩ (.cons ⟨1, rfl, rfl⟩ (.cons ⟨2, rfl, rfl⟩
    (.cons ⟨3, rfl, rfl⟩ (.cons ⟨4, rfl, rfl⟩ (.cons ⟨5, rfl, rfl⟩ (.nil 0 True.intro))))))

/-- The source endpoint path retains every original boundary occurrence, including the three stationary sides. -/
private theorem path_original : path.readSteps (fun step => step.val) = JacobianTriangle.word := by rfl

/-- The source endpoint path returns its actual original initial anchor after all six occurrences. -/
private theorem path_closed : path.terminal = 0 := by rfl

/-- Step output reads the original retained six-entry observation bank. -/
private def stepOutput {start finish : Fin 3} (step : Step start finish) := head step.val

/-- Step count reads the original independent comparison, retaining every local cut correction. -/
private def stepCount {start finish : Fin 3} (step : Step start finish) := count step.val

/-- A source endpoint step adopts only the proved original incidence indices of its retained local relation. -/
private def stepReading {start finish : Fin 3} (step : Step start finish) :
    Endpoint.Reading (stepOutput step) (anchor start) (anchor finish) Anchors.canonicalFolds.1 (stepCount step) :=
  Eq.mp (congrArg₂ (fun initial terminal => Endpoint.Reading (head step.val) (anchor initial) (anchor terminal)
    Anchors.canonicalFolds.1 (count step.val)) step.property.1 step.property.2) (readings.get step.val)

/-- Cache only the missing whole six-source productive fold from its same saved original observations. -/
private def output := Sum.sumList (JacobianTriangle.word.map head)

/-- The actual whole output retains its exact original ordered six-entry head fold. -/
private theorem output_original : output = Sum.sumList (JacobianTriangle.word.map head) := by rfl

/-- The source path reads the same retained original whole source-head word. -/
private theorem path_outputs : path.readSteps stepOutput = JacobianTriangle.word.map head := by rfl

/-- The source path reads the same original crossing word rather than individual displacement windings. -/
private theorem path_counts : path.readSteps stepCount = JacobianTriangle.word.map count := by rfl

/-- The actual ordered source count is one by true raw comparison incidence and independent calibration. -/
private theorem source_count : (path.readSteps stepCount).foldr Int.add 0 = 1 :=
  (congrArg (fun values : List Int => values.foldr Int.add 0) path_counts).trans
    (((Fold.int_foldl_add (JacobianTriangle.word.map count) 0).trans
      (Purelib.Data.Int.Arithmetic.zero_add _)).symm.trans
      crossings)

/-- Genuine cached endpoint incidence telescopes the complete original source word with crossing coefficient one. -/
private def wholeReading : Endpoint.Reading output (anchor 0) (anchor 0) Anchors.canonicalFolds.1 1 :=
  Eq.mp (congrArg (fun actual => Endpoint.Reading output (anchor 0) (anchor 0) Anchors.canonicalFolds.1 actual)
    source_count)
    (Endpoint.Reading.path_ofObservations anchor Anchors.canonicalFolds.1 stepOutput stepCount stepReading path output
      (output_original.trans (congrArg Sum.sumList path_outputs.symm)))

/-- Actual endpoint cancellation identifies the same retained whole raw-source fold with its same canonical period. -/
private def source_period : NamedEquivalent output.name Anchors.canonicalFolds.1.name := by
  have actual := wholeReading
  dsimp only [Endpoint.Reading] at actual
  rewrite [show ((1 : Int) : Canonical) = 1 by decide] at actual
  let period := Anchors.canonicalFolds.1
  let zero := CoherentNamed.Coherence.exact 0
  have cleared := Congruence.coherentAdd_respects (subtractName (anchor 0) (anchor 0)) zero
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (1 : Canonical)) period) period
    (Neg.coherentAdd_neg_right (anchor 0)) (Mul.coherentMul_one_left period)
  exact actual.trans (cleared.trans (Add.coherentAdd_zero_left period))

end Raw.Aggregate

end Jacobian.Boundary.SurfaceReference.Triangle

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
