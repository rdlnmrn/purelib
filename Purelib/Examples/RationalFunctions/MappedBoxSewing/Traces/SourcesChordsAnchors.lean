module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources.Chords
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsSlope
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsRadial

import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
public import Purelib.Approximation.Gaussian.Coherent.Additive
public import Purelib.Geometry.Rational.Polygon.Turning.Realization
public import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Data.Rat.Interval.Basic
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Program.Word
public import Purelib.Topology.Chain.PathBoundary
import Purelib.Tactic.QuotientFreeOmega
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source
import Purelib.RationalFunctions.Curve.Turning.Program
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Bounds.Horner
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover.Chords
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Interval.Partition.Chain
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Gaussian.Basic
import Purelib.Integration.Program.Gaussian.Cached.Basic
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
/-- Read each same original root scanner's actual initial direction without another normalization. -/
@[expose] public def firstPhases := vectorOfFn fun root : Fin 4 => (scans.get root).traversal.initial.direction
/-- Read the independently retained terminal direction of each same original physical trace. -/
@[expose] public def lastPhases := vectorOfFn fun root : Fin 4 => (scans.get root).traversal.terminal.direction
/-- Construct the four original canonical diamond curves once, shared by all actual physical side roots. -/
@[expose] public def canonicalCurves := vectorOfFn Line.Radial.diamondSide
/-- Retain each shared canonical curve's original differential and preparation once. -/
public def canonicalPreparations := DependentVector.ofFn fun entry : Fin 4 =>
  Prepared.ofCurve (canonicalCurves entry) 0 1
/-- Construct one genuine parameter-one canonical source bank on those same shared original curves. -/
@[expose] public def canonical := Diamond.Source.ofPrepared 1 (by decide) canonicalCurves (vectorOfFn_apply _)
  canonicalPreparations
/-- Retain that same original source bank's certified period program outside all four physical root callbacks. -/
@[expose] public def canonicalPeriod := canonical.periodProgram
/-- Complete each same canonical quarter observation once for the shared whole period and endpoint folds. -/
@[expose] public def canonicalHeads := vectorOfFn fun entry : Fin 4 => (canonical.programs entry).output
/-- Fold only the same four retained canonical heads in their original signed source order. -/
@[expose] public def canonicalOutput := Sum.sumList
  [canonicalHeads 0, canonicalHeads 1, canonicalHeads 2, canonicalHeads 3]
/-- The shared canonical whole output retains its exact original quarter-program word provenance. -/
public theorem canonicalOutput_original : canonicalOutput = RefinementProgram.outputSum canonical.word := by
  have heads : [canonicalHeads 0, canonicalHeads 1, canonicalHeads 2, canonicalHeads 3] =
      [(canonical.programs 0).output, (canonical.programs 1).output,
        (canonical.programs 2).output, (canonical.programs 3).output] := by
    rewrite [show canonicalHeads 0 = _ from vectorOfFn_apply _ _,
      show canonicalHeads 1 = _ from vectorOfFn_apply _ _, show canonicalHeads 2 = _ from vectorOfFn_apply _ _,
      show canonicalHeads 3 = _ from vectorOfFn_apply _ _]
    rfl
  exact (congrArg Sum.sumList heads).trans (RefinementProgram.outputSum_eq_sumList canonical.word).symm
/-- Retain the missing complete canonical geometric fold on the same shared four-program word. -/
@[expose] public def canonicalGeometric := RefinementProgram.geometricSum canonical.word
/-- Keep the same shared original canonical output and complete geometric observation together. -/
@[expose] public def canonicalFolds := (canonicalOutput, canonicalGeometric)
/-- Construct only each missing initial prefix from its same independently retained root sample. -/
@[expose] public def firstPrefixes := DependentVector.ofFn fun root : Fin 4 =>
  Endpoint.Prefix.ofDirection canonical (firstPhases root)
/-- Construct only each missing terminal prefix from the same original physical scanner's saved sample. -/
@[expose] public def lastPrefixes := DependentVector.ofFn fun root : Fin 4 =>
  Endpoint.Prefix.ofDirection canonical (lastPhases root)
/-- Retain the original initial-prefix output heads before endpoint and whole-word comparisons consume them. -/
@[expose] public def firstPrefixOutputs := vectorOfFn fun root : Fin 4 => (firstPrefixes.get root).program.output
/-- Retain the original terminal-prefix output heads independently of their initial-prefix counterparts. -/
@[expose] public def lastPrefixOutputs := vectorOfFn fun root : Fin 4 => (lastPrefixes.get root).program.output
/-- Build each actual preceding-quarter and initial-prefix fold using only the same shared original heads. -/
@[expose] public def firstRaw := vectorOfFn fun root : Fin 4 =>
  Endpoint.folds canonical (firstPrefixes.get root).quadrant (firstPrefixes.get root).program
    canonicalHeads (firstPrefixOutputs root)
/-- Build each corresponding terminal fold using the same canonical heads and genuine original terminal prefix. -/
@[expose] public def lastRaw := vectorOfFn fun root : Fin 4 =>
  Endpoint.folds canonical (lastPrefixes.get root).quadrant (lastPrefixes.get root).program
    canonicalHeads (lastPrefixOutputs root)
/-- Retain the original included-cut convention on each same initial endpoint and shared period observation. -/
@[expose] public def firstEndpoints := vectorOfFn fun root : Fin 4 => Endpoint.ofFolds
  (firstPrefixes.get root).quadrant (firstPrefixes.get root).time (firstRaw root) canonicalFolds
/-- Keep that same original convention on each actual terminal anchor without identifying independent prefixes. -/
@[expose] public def lastEndpoints := vectorOfFn fun root : Fin 4 => Endpoint.ofFolds
  (lastPrefixes.get root).quadrant (lastPrefixes.get root).time (lastRaw root) canonicalFolds
/-- Retain the original endpoint discrepancy and independent full signed scanner coefficient on the same period. -/
@[expose] public def readings := vectorOfFn fun root : Fin 4 => CoherentNamed.add
  (subtractName (lastEndpoints root).1 (firstEndpoints root).1)
  (CoherentNamed.mul (CoherentNamed.Coherence.exact ((scans.get root).traversal.crossings : Canonical))
    canonicalFolds.1)
/-- The same actual original physical cover retains a nonempty ordered leaf inventory. -/
private theorem leafCount_positive (root : Fin 4) : 0 < (leaves.get root).length :=
  Eq.mp (congrArg (fun count : Nat => 0 < count) (congrArg List.length (leaves_original root)).symm)
    (covers.get root).leaves_length_pos
/-- The original first shared cut is the actual physical Trace's same initial parameter point. -/
private theorem initialCut_original (root : Fin 4) :
    (geometry.get root).points 0 = (retained.get root).output.outputCurve.point 0 :=
  ((geometry.get root).points_original _).trans (congrArg (retained.get root).output.outputCurve.point
    (Partition.Interval.Chain.endpoint_initial (geometry.get root).chain))
/-- The retained final shared cut reads the same actual physical Trace terminal point. -/
private theorem terminalCut_original (root : Fin 4) :
    (geometry.get root).points (Fin.last (geometry.get root).word.length) =
      (retained.get root).output.outputCurve.point 1 :=
  ((geometry.get root).points_original _).trans (congrArg (retained.get root).output.outputCurve.point
    (Partition.Interval.Chain.endpoint_last (geometry.get root).word 1))
/-- Each original raw chord is defined on its whole parameter line by the same retained endpoint segment. -/
private theorem raw_defined (root : Fin 4) (index : Fin (leaves.get root).length) (time : Rational) :
    ((geometry.get root).curves index).denominatorAt time ≠ 0 :=
  Eq.mpr (congrArg (fun curve : RationalCurve => curve.denominatorAt time ≠ 0)
    ((geometry.get root).curves_original index))
    (Line.segment_defined ((geometry.get root).first index) ((geometry.get root).last index) time)
/-- The same raw comparison's actual initial sample reads its original shared first physical point. -/
private theorem rawFirst_point (root : Fin 4) (index : Fin (leaves.get root).length) :
    ((geometry.get root).curves index).point ((geometry.get root).comparisons.get index).interval.lower =
      (geometry.get root).first index :=
  (congrArg (fun time => ((geometry.get root).curves index).point time)
    (((geometry.get root).comparisons.get index).start_eq.trans
      ((geometry.get root).preparations.get index).edge_start)).trans
    ((congrArg (fun curve : RationalCurve => curve.point 0) ((geometry.get root).curves_original index)).trans
      (Line.segment_endpoints ((geometry.get root).first index) ((geometry.get root).last index)).1)
/-- The same raw comparison's actual terminal sample reads the original next shared physical point. -/
private theorem rawLast_point (root : Fin 4) (index : Fin (leaves.get root).length) :
    ((geometry.get root).curves index).point ((geometry.get root).comparisons.get index).interval.upper =
      (geometry.get root).last index :=
  (congrArg (fun time => ((geometry.get root).curves index).point time)
    (((geometry.get root).comparisons.get index).stop_eq.trans
      ((geometry.get root).preparations.get index).edge_stop)).trans
    ((congrArg (fun curve : RationalCurve => curve.point 1) ((geometry.get root).curves_original index)).trans
      (Line.segment_endpoints ((geometry.get root).first index) ((geometry.get root).last index)).2)
/-- Every same normalized segment retains the original raw comparison's complete terminal direction. -/
private theorem segment_terminal (root : Fin 4) (index : Fin (leaves.get root).length) :
    ((Radial.segments.get root).get index).product =
      ((geometry.get root).comparisons.get index).traversal.terminal.direction :=
  (congrArg (fun segment : Turning.Segment
    ((geometry.get root).comparisons.get index).traversal.initial.direction
    ((geometry.get root).comparisons.get index).traversal.turn => segment.product)
    (Radial.segments_original root index)).trans
    (Turning.Segment.ofAffineComparison_product ((geometry.get root).comparisons.get index)
      ((geometry.get root).first index) ((geometry.get root).last index)
      (Radial.real root index) (Radial.imaginary root index)
      ((geometry.get root).preparations.get index).edge_start
      ((geometry.get root).preparations.get index).edge_stop
      ((geometry.get root).cell index).axis (Radial.products root index))
/-- Shared physical cut points identify both actual original adjacent raw endpoint normalizations. -/
private theorem raw_meeting (root : Fin 4) (index next : Fin (leaves.get root).length)
    (adjacent : next.val = index.val + 1) :
    ((geometry.get root).comparisons.get index).traversal.terminal.direction =
      ((geometry.get root).comparisons.get next).traversal.initial.direction := by
  have vertex : (geometry.get root).finishes index = (geometry.get root).starts next :=
    Fin.ext (((geometry.get root).finishes_val index).trans
      (adjacent.symm.trans ((geometry.get root).starts_val next).symm))
  have pointsMeet : (geometry.get root).last index = (geometry.get root).first next :=
    ((geometry.get root).last_original index).trans
      ((congrArg (geometry.get root).points vertex).trans ((geometry.get root).first_original next).symm)
  exact ((geometry.get root).preparations.get index).sample_direction_eq_of_point_eq
    ((geometry.get root).preparations.get next) 1
    ((geometry.get root).comparisons.get index).interval.upper
    ((geometry.get root).comparisons.get next).interval.lower
    ((geometry.get root).comparisons.get index).traversal.terminal
    ((geometry.get root).comparisons.get next).traversal.initial
    (raw_defined root index _) (raw_defined root next _)
    ((rawLast_point root index).trans (pointsMeet.trans (rawFirst_point root next).symm))
/-- The last raw chord sample meets the same retained original physical root terminal anchor. -/
private theorem raw_last (root : Fin 4) (index : Fin (leaves.get root).length)
    (last : index.val + 1 = (leaves.get root).length) :
    ((geometry.get root).comparisons.get index).traversal.terminal.direction = lastPhases root := by
  have vertex : (geometry.get root).finishes index = Fin.last (geometry.get root).word.length :=
    Fin.ext (((geometry.get root).finishes_val index).trans
      (last.trans (geometry.get root).word_length.symm))
  have original : (geometry.get root).last index = (retained.get root).output.outputCurve.point 1 :=
    ((geometry.get root).last_original index).trans
      ((congrArg (geometry.get root).points vertex).trans (terminalCut_original root))
  have rootParameter : (scans.get root).interval.upper = 1 :=
    congrArg Purelib.Data.Rat.Interval.Bounds.upper (scan_interval root)
  have matched := ((geometry.get root).preparations.get index).sample_direction_eq_of_point_eq
    (retained.get root).output.outputPrepared 1 ((geometry.get root).comparisons.get index).interval.upper
    (scans.get root).interval.upper ((geometry.get root).comparisons.get index).traversal.terminal
    (scans.get root).traversal.terminal (raw_defined root index _) (domain root _)
    ((rawLast_point root index).trans (original.trans
      (congrArg (retained.get root).output.outputCurve.point rootParameter).symm))
  exact matched.trans (vectorOfFn_apply (fun root : Fin 4 =>
    (scans.get root).traversal.terminal.direction) root).symm
/-- The first raw chord sample meets the same retained original physical root initial anchor. -/
private theorem raw_first (root : Fin 4) :
    ((geometry.get root).comparisons.get ⟨0, leafCount_positive root⟩).traversal.initial.direction =
      firstPhases root := by
  let index : Fin (leaves.get root).length := ⟨0, leafCount_positive root⟩
  have vertex : (geometry.get root).starts index = (0 : Fin ((geometry.get root).word.length + 1)) :=
    Fin.ext ((geometry.get root).starts_val index)
  have original : (geometry.get root).first index = (retained.get root).output.outputCurve.point 0 :=
    ((geometry.get root).first_original index).trans
      ((congrArg (geometry.get root).points vertex).trans (initialCut_original root))
  have rootParameter : (scans.get root).interval.lower = 0 :=
    congrArg Purelib.Data.Rat.Interval.Bounds.lower (scan_interval root)
  have matched := ((geometry.get root).preparations.get index).sample_direction_eq_of_point_eq
    (retained.get root).output.outputPrepared 1 ((geometry.get root).comparisons.get index).interval.lower
    (scans.get root).interval.lower ((geometry.get root).comparisons.get index).traversal.initial
    (scans.get root).traversal.initial (raw_defined root index _) (domain root _)
    ((rawFirst_point root index).trans (original.trans
      (congrArg (retained.get root).output.outputCurve.point rootParameter).symm))
  exact matched.trans (vectorOfFn_apply (fun root : Fin 4 =>
    (scans.get root).traversal.initial.direction) root).symm
/-- Read the original raw initial direction at a genuine shared vertex and the same last anchor beyond it. -/
private def directionAt (root : Fin 4) (vertex : Fin ((leaves.get root).length + 1)) : Direction 1 :=
  if within : vertex.val < (leaves.get root).length then
    ((geometry.get root).comparisons.get ⟨vertex.val, within⟩).traversal.initial.direction else lastPhases root
/-- Retain those same original vertex directions once for every actual physical root. -/
private def normalizedDirections := DependentVector.ofFn fun root : Fin 4 => vectorOfFn (directionAt root)
/-- A saved shared vertex reads its original same-root conditional direction. -/
private theorem normalizedDirection_original (root : Fin 4) (vertex : Fin ((leaves.get root).length + 1)) :
    (normalizedDirections.get root) vertex = directionAt root vertex := by
  have row : normalizedDirections.get root = vectorOfFn (directionAt root) := DependentVector.ofFn_get _ root
  exact (congrArg (fun values : VectorData (Direction 1) ((leaves.get root).length + 1) => values vertex) row).trans
    (vectorOfFn_apply _ vertex)
/-- The original raw initial sample is the saved normalization of its same shared physical vertex. -/
private theorem normalized_first (root : Fin 4) (index : Fin (leaves.get root).length) :
    ((geometry.get root).comparisons.get index).traversal.initial.direction =
      (normalizedDirections.get root) index.castSucc := by
  have actual : directionAt root index.castSucc =
      ((geometry.get root).comparisons.get index).traversal.initial.direction := by
    change (if within : index.val < (leaves.get root).length then
      ((geometry.get root).comparisons.get ⟨index.val, within⟩).traversal.initial.direction
      else lastPhases root) = ((geometry.get root).comparisons.get index).traversal.initial.direction
    rewrite [dite_eq_left index.isLt]
    rfl
  exact ((normalizedDirection_original root index.castSucc).trans actual).symm
/-- True physical cut incidence identifies each normalized terminal with the same next shared vertex. -/
private theorem normalized_last (root : Fin 4) (index : Fin (leaves.get root).length) :
    ((Radial.segments.get root).get index).product = (normalizedDirections.get root) index.succ := by
  have actual : ((geometry.get root).comparisons.get index).traversal.terminal.direction =
      directionAt root index.succ := by
    dsimp only [directionAt, Fin.succ]
    by_cases within : index.val + 1 < (leaves.get root).length
    · rewrite [dite_eq_left within]
      exact raw_meeting root index ⟨index.val + 1, within⟩ rfl
    · rewrite [dite_eq_right within]
      have last : index.val + 1 = (leaves.get root).length := by omega0
      exact raw_last root index last
  exact (segment_terminal root index).trans
    (actual.trans (normalizedDirection_original root index.succ).symm)
/-- The first shared physical cut retains the same original root scanner's initial sample. -/
private theorem normalized_initial (root : Fin 4) : (normalizedDirections.get root) 0 = firstPhases root := by
  have actual : directionAt root 0 = firstPhases root := by
    change (if within : 0 < (leaves.get root).length then
      ((geometry.get root).comparisons.get ⟨0, within⟩).traversal.initial.direction
      else lastPhases root) = firstPhases root
    rewrite [dite_eq_left (leafCount_positive root)]
    exact raw_first root
  exact (normalizedDirection_original root 0).trans actual
/-- The last shared vertex is the same retained original terminal anchor. -/
private theorem normalized_terminal (root : Fin 4) :
    (normalizedDirections.get root) (Fin.last (leaves.get root).length) = lastPhases root := by
  have actual : directionAt root (Fin.last (leaves.get root).length) = lastPhases root := by
    dsimp only [directionAt, Fin.last]
    rewrite [dite_eq_right (Nat.lt_irrefl (leaves.get root).length)]
    rfl
  exact (normalizedDirection_original root _).trans actual
/-- The actual physical cut word gives the normalized sources' original signed endpoint path. -/
public theorem normalizedPath (root : Fin 4) : PathBoundary.PathEndpoints
    (fun index : Fin (leaves.get root).length =>
      ((geometry.get root).comparisons.get index).traversal.initial.direction)
    (fun index => ((Radial.segments.get root).get index).product)
    (Slope.positions.get root) (firstPhases root) (lastPhases root) := by
  have actual := PathBoundary.pathEndpoints_consecutive (leaves.get root).length (normalizedDirections.get root)
    (fun index => ((geometry.get root).comparisons.get index).traversal.initial.direction)
    (fun index => ((Radial.segments.get root).get index).product)
    (normalized_first root) (normalized_last root)
  have positionsOriginal : Slope.positions.get root = List.ofFn (fun index : Fin (leaves.get root).length => index) :=
    DependentVector.ofFn_get _ root
  exact Eq.mpr (congrArg (fun entries => PathBoundary.PathEndpoints
    (fun index : Fin (leaves.get root).length =>
      ((geometry.get root).comparisons.get index).traversal.initial.direction)
    (fun index => ((Radial.segments.get root).get index).product)
    entries (firstPhases root) (lastPhases root)) positionsOriginal)
    ((actual.castStart (normalized_initial root)).castFinish (normalized_terminal root))
/-- Retain the saved normalized curve pointers in the same original physical cut order. -/
@[expose] public def normalizedCurves := DependentVector.ofFn fun root : Fin 4 =>
  Segment.Sources.curveRows (segments := Radial.segments.get root) (Radial.sourceRows.get root)
/-- Every normalized curve table entry reads the same retained original source-row owner. -/
public theorem normalizedCurve_original (root : Fin 4) (index : Fin (leaves.get root).length) :
    (normalizedCurves.get root) index = ((Radial.sourceRows.get root).get index).curve := by
  have original : normalizedCurves.get root =
      Segment.Sources.curveRows (segments := Radial.segments.get root) (Radial.sourceRows.get root) :=
    DependentVector.ofFn_get _ root
  exact (congrArg (fun row : VectorData RationalCurve (leaves.get root).length => row index) original).trans
    (Segment.Sources.curveRows_get (segments := Radial.segments.get root) (Radial.sourceRows.get root) index)
/-- Each retained normalized source curve has its true original raw-sample endpoint line. -/
private theorem normalizedCurve_endpoints (root : Fin 4) (index : Fin (leaves.get root).length) :
    (normalizedCurves.get root) index = Line.segment
      (Turning.point ((geometry.get root).comparisons.get index).traversal.initial.direction)
      (Turning.point ((Radial.segments.get root).get index).product) :=
  (normalizedCurve_original root index).trans ((Radial.sourceRows.get root).get index).curve_original
/-- The same retained curve bank determines the exact original whole preparation row type. -/
@[expose] public def WholeRows (root : Fin 4) := DependentVector fun index : Fin (leaves.get root).length =>
  Prepared ((normalizedCurves.get root) index) 0 1
/-- Adopt the complete same saved preparations under only their exact curve-table equations. -/
@[expose] public def normalizedWholeRows (root : Fin 4) : WholeRows root :=
  Segment.Sources.preparationRows (segments := Radial.segments.get root) (Radial.sourceRows.get root)
    (normalizedCurves.get root)
    (normalizedCurve_original root)
/-- Retain every same original complete preparation before source and primitive comparisons consume it. -/
@[expose] public def normalizedWhole : DependentVector WholeRows := .ofFn normalizedWholeRows
/-- Each materialized preparation retains its original cleared edge. -/
public theorem normalizedWhole_edge (root : Fin 4) (index : Fin (leaves.get root).length) :
    ((normalizedWhole.get root).get index).edge = ((Radial.sourceRows.get root).get index).prepared.edge := by
  have first : normalizedWhole.get root = normalizedWholeRows root := DependentVector.ofFn_get _ root
  have last : (normalizedWholeRows root).get index =
      ((Radial.sourceRows.get root).get index).prepared.cast (normalizedCurve_original root index).symm :=
    Segment.Sources.preparationRows_get (segments := Radial.segments.get root) (Radial.sourceRows.get root)
      (normalizedCurves.get root)
      (normalizedCurve_original root) index
  exact (congrArg (fun rows : WholeRows root => (rows.get index).edge) first).trans
    ((congrArg Prepared.edge last).trans (Prepared.cast_edge _ _))
/-- The same retained whole preparation indices determine the original normalized comparison row family. -/
@[expose] public def ScanRows (root : Fin 4) := DependentVector fun index : Fin (leaves.get root).length =>
  Comparison ((normalizedWhole.get root).get index).edge 1
/-- Adopt each independent source-row comparison under only its exact saved original cleared-edge equation. -/
public def normalizedScanRows (root : Fin 4) : ScanRows root :=
  Segment.Sources.comparisonRows (segments := Radial.segments.get root) (Radial.sourceRows.get root)
    (normalizedCurves.get root)
    (normalizedWhole.get root) (normalizedWhole_edge root)
/-- Retain the same independently computed normalized comparisons before word and source interpretation. -/
@[expose] public def normalizedScans : DependentVector ScanRows := .ofFn normalizedScanRows
/-- Every saved normalized comparison is the original source scan with only its erased exact edge transport. -/
public theorem normalizedScan_original (root : Fin 4) (index : Fin (leaves.get root).length) :
    (normalizedScans.get root).get index =
      ((Radial.sourceRows.get root).get index).comparison.cast (normalizedWhole_edge root index).symm := by
  have first : normalizedScans.get root = normalizedScanRows root := DependentVector.ofFn_get _ root
  have last : (normalizedScanRows root).get index =
      ((Radial.sourceRows.get root).get index).comparison.cast (normalizedWhole_edge root index).symm :=
    Segment.Sources.comparisonRows_get (segments := Radial.segments.get root) (Radial.sourceRows.get root)
      (normalizedCurves.get root)
      (normalizedWhole.get root) (normalizedWhole_edge root) index
  exact (congrArg (fun rows : ScanRows root => rows.get index) first).trans last
/-- Same source-row endpoints determine the exact original normalized partition family. -/
@[expose] public def PartitionRows (root : Fin 4) := DependentVector fun index : Fin (leaves.get root).length =>
  AxisPartition 0 1 (cuts (Turning.point ((geometry.get root).comparisons.get index).traversal.initial.direction)
    (Turning.point ((Radial.segments.get root).get index).product))
/-- Read the same original partition row without rebuilding cuts or cell floors. -/
public def normalizedPartitionRows (root : Fin 4) : PartitionRows root :=
  Segment.Sources.partitionRows (segments := Radial.segments.get root) (Radial.sourceRows.get root)
/-- Retain every same original normalized partition before cell and whole-word comparisons. -/
@[expose] public def normalizedPartitions : DependentVector PartitionRows := .ofFn normalizedPartitionRows
/-- Each saved partition table entry is exactly its original retained source partition. -/
public theorem normalizedPartition_original (root : Fin 4) (index : Fin (leaves.get root).length) :
    (normalizedPartitions.get root).get index = Radial.partition root index := by
  have first : normalizedPartitions.get root = normalizedPartitionRows root := DependentVector.ofFn_get _ root
  have last : (normalizedPartitionRows root).get index = Radial.partition root index :=
    Segment.Sources.partitionRows_get (segments := Radial.segments.get root) (Radial.sourceRows.get root) index
  exact (congrArg (fun rows : PartitionRows root => rows.get index) first).trans last
/-- The same retained curve and partition indices determine the complete original cell-row family. -/
@[expose] public def CellRows (root : Fin 4) := DependentVector fun index : Fin (leaves.get root).length =>
  CellPrograms ((normalizedCurves.get root) index)
    (Turning.point ((geometry.get root).comparisons.get index).traversal.initial.direction)
    (Turning.point ((Radial.segments.get root).get index).product) 1 ((normalizedPartitions.get root).get index)
/-- Adopt each same full original cell payload through only its exact retained index equations. -/
public def normalizedCellRows (root : Fin 4) : CellRows root :=
  Segment.Sources.cellRows (segments := Radial.segments.get root) (Radial.sourceRows.get root)
    (normalizedCurves.get root)
    (normalizedCurve_original root) (normalizedPartitions.get root) (normalizedPartition_original root)
/-- Retain the same complete normalized cell rows before any operational comparison callbacks. -/
@[expose] public def normalizedCells : DependentVector CellRows := .ofFn normalizedCellRows
/-- Every materialized cell row retains its exact original full-payload adoption. -/
public theorem normalizedCell_original (root : Fin 4) (index : Fin (leaves.get root).length) :
    (normalizedCells.get root).get index = Realization.Sources.cellsInTable
      ((Radial.sourceRows.get root).get index).cells (normalizedCurve_original root index).symm
      (normalizedPartition_original root index).symm := by
  have first : normalizedCells.get root = normalizedCellRows root := DependentVector.ofFn_get _ root
  have last : (normalizedCellRows root).get index = Realization.Sources.cellsInTable
      ((Radial.sourceRows.get root).get index).cells (normalizedCurve_original root index).symm
      (normalizedPartition_original root index).symm :=
    Segment.Sources.cellRows_get (segments := Radial.segments.get root) (Radial.sourceRows.get root)
      (normalizedCurves.get root)
      (normalizedCurve_original root) (normalizedPartitions.get root) (normalizedPartition_original root) index
  exact (congrArg (fun rows : CellRows root => rows.get index) first).trans last
/-- Read the same cell matrix arrays before any requested comparison uses them. -/
@[expose] public def normalizedMatrices := DependentVector.ofFn fun root : Fin 4 =>
  CellPrograms.matrixRows (normalizedCells.get root)
/-- Retain the original already-computed restricted matrices without another homography. -/
@[expose] public def normalizedRestricted := DependentVector.ofFn fun root : Fin 4 =>
  CellPrograms.restrictionRows (normalizedCells.get root)
/-- Retain the same original radial cell floor arrays. -/
@[expose] public def normalizedMinima := DependentVector.ofFn fun root : Fin 4 =>
  CellPrograms.minimumRows (normalizedCells.get root)
/-- Retain the complete original physical cell preparations. -/
@[expose] public def normalizedPhysical := DependentVector.ofFn fun root : Fin 4 =>
  CellPrograms.physicalRows (normalizedCells.get root)
/-- The same materialized matrix entry reads its retained original cell matrix. -/
public theorem normalizedMatrix_original (root : Fin 4) (index : Fin (leaves.get root).length)
    (cell : Fin ((normalizedPartitions.get root).get index).count) :
    ((normalizedMatrices.get root).get index) cell =
      CellPrograms.matrix ((normalizedCells.get root).get index) cell := by
  have rows : normalizedMatrices.get root = CellPrograms.matrixRows (normalizedCells.get root) :=
    DependentVector.ofFn_get _ root
  have row := congrArg (fun values => DependentVector.get values index) rows
  exact (congrArg (fun values : VectorData _ _ => values cell) row).trans
    ((congrArg (fun values : VectorData _ _ => values cell)
      (CellPrograms.matrixRows_get (normalizedCells.get root) index)).trans (CellPrograms.matrices_get _ cell))
/-- Read the original independent projected preparations through those same retained matrix equations. -/
@[expose] public def normalizedProjected := DependentVector.ofFn fun root : Fin 4 =>
  CellPrograms.projectionRows (normalizedCells.get root) (normalizedMatrices.get root) (normalizedMatrix_original root)
/-- Read each same original radial program array without constructing another source. -/
@[expose] public def normalizedPrograms := DependentVector.ofFn fun root : Fin 4 =>
  CellPrograms.programRows (normalizedCells.get root)
/-- Read each already-completed original radial head array without replaying its output. -/
@[expose] public def normalizedHeads := DependentVector.ofFn fun root : Fin 4 =>
  CellPrograms.headRows (normalizedCells.get root)
/-- The same retained cell row contains precisely its original ordered program word. -/
private theorem normalizedRow_original (root : Fin 4) (index : Fin (leaves.get root).length) :
    List.ofFn (fun cell : Fin ((normalizedPartitions.get root).get index).count =>
      ((normalizedPrograms.get root).get index) cell) =
      List.ofFn (fun cell : Fin (Radial.partition root index).count =>
        CellPrograms.program ((Radial.sourceRows.get root).get index).cells cell) := by
  have rows : normalizedPrograms.get root = CellPrograms.programRows (normalizedCells.get root) :=
    DependentVector.ofFn_get _ root
  have row := congrArg (fun values => DependentVector.get values index) rows
  have words := congrArg (fun values : VectorData RefinementProgram
    ((normalizedPartitions.get root).get index).count => List.ofFn (fun cell => values cell)) row
  have original := congrArg (fun values : VectorData RefinementProgram
    ((normalizedPartitions.get root).get index).count => List.ofFn (fun cell => values cell))
    (CellPrograms.programRows_get (normalizedCells.get root) index)
  have entries := ofFn_congr fun cell => CellPrograms.programs_get ((normalizedCells.get root).get index) cell
  have adopted := congrArg (fun cells : CellPrograms ((normalizedCurves.get root) index)
      (Turning.point ((geometry.get root).comparisons.get index).traversal.initial.direction)
      (Turning.point ((Radial.segments.get root).get index).product) 1
      ((normalizedPartitions.get root).get index) =>
        List.ofFn (fun cell => CellPrograms.program cells cell)) (normalizedCell_original root index)
  exact words.trans (original.trans (entries.trans
    (adopted.trans (Realization.Sources.cellsInTable_word _ _ _))))
/-- Retain the original bounded normalized cell inventory along the same physical cut word. -/
@[expose] public def normalizedOccurrences := DependentVector.ofFn fun root : Fin 4 =>
  Primitive.wordCells (normalizedPartitions.get root) (Slope.positions.get root)
/-- Exact cell-row identities preserve the complete original normalized program word and every occurrence. -/
public theorem normalizedWord_table (root : Fin 4) :
    (normalizedOccurrences.get root).map (fun entry => ((normalizedPrograms.get root).get entry.1) entry.2) =
      Radial.normalizedWord root := by
  have actual := Prepared.partition_word_inventory
    (fun index => ((normalizedPartitions.get root).get index).count) (normalizedPrograms.get root)
    (fun index => List.ofFn (fun cell : Fin (Radial.partition root index).count =>
      CellPrograms.program ((Radial.sourceRows.get root).get index).cells cell))
    (fun index => (vectorOfFn_apply _ index).trans (normalizedRow_original root index).symm)
    (Slope.positions.get root) (normalizedOccurrences.get root)
    ((DependentVector.ofFn_get _ root).trans
      (Primitive.wordCells_eq (normalizedPartitions.get root) (Slope.positions.get root)))
  let originalPrograms := DependentVector.ofFn fun index : Fin (leaves.get root).length =>
    CellPrograms.programs ((Radial.sourceRows.get root).get index).cells
  have rows (index : Fin (leaves.get root).length) :
      List.ofFn (fun cell : Fin (Radial.partition root index).count => (originalPrograms.get index) cell) =
        List.ofFn (fun cell : Fin (Radial.partition root index).count =>
          CellPrograms.program ((Radial.sourceRows.get root).get index).cells cell) := by
    have original : originalPrograms.get index = CellPrograms.programs ((Radial.sourceRows.get root).get index).cells :=
      DependentVector.ofFn_get _ index
    exact (congrArg (fun values : VectorData RefinementProgram (Radial.partition root index).count =>
      List.ofFn (fun cell => values cell)) original).trans
        (ofFn_congr fun cell => CellPrograms.programs_get _ cell)
  have old := Prepared.partition_word_inventory (fun index => (Radial.partition root index).count) originalPrograms
    (fun index => List.ofFn (fun cell : Fin (Radial.partition root index).count =>
      CellPrograms.program ((Radial.sourceRows.get root).get index).cells cell))
    (fun index => (vectorOfFn_apply _ index).trans (rows index).symm)
    (Slope.positions.get root) (Radial.intervalOccurrences.get root) (DependentVector.ofFn_get _ root)
  have table :
      (Radial.intervalOccurrences.get root).map (fun entry => (originalPrograms.get entry.1) entry.2) =
        (Radial.intervalOccurrences.get root).map (fun entry =>
          CellPrograms.program ((Radial.sourceRows.get root).get entry.1).cells entry.2) :=
    map_congr_left fun entry _ =>
      (congrArg (fun values : VectorData RefinementProgram (Radial.partition root entry.1).count => values entry.2)
        (DependentVector.ofFn_get (fun index : Fin (leaves.get root).length =>
          CellPrograms.programs ((Radial.sourceRows.get root).get index).cells) entry.1)).trans
            (CellPrograms.programs_get _ entry.2)
  have readings := table.trans (Radial.normalizedWord_mapping root).symm
  exact actual.trans (old.symm.trans readings)
/-- Retain only the missing complete geometric folds on the same already saved normalized program words. -/
@[expose] public def normalizedGeometric := vectorOfFn fun root : Fin 4 =>
  RefinementProgram.geometricSum (Radial.normalizedWord root)
/-- The same saved complete output folds exactly the retained normalized cell occurrence word. -/
private theorem normalizedOutput_table (root : Fin 4) : Radial.normalizedOutput root = RefinementProgram.outputSum
    ((normalizedOccurrences.get root).map (fun entry => ((normalizedPrograms.get root).get entry.1) entry.2)) :=
  (Radial.normalizedOutput_original root).trans
    (congrArg RefinementProgram.outputSum (normalizedWord_table root)).symm
/-- The actual shared canonical head table keeps every original quarter observation. -/
public theorem canonicalHead_original (entry : Fin 4) : canonicalHeads entry = (canonical.programs entry).output :=
  vectorOfFn_apply _ entry
/-- The retained initial prefix head is the original same program observation. -/
public theorem firstPrefixOutput_original (root : Fin 4) :
    firstPrefixOutputs root = (firstPrefixes.get root).program.output := vectorOfFn_apply _ root
/-- The retained terminal prefix head is its independent original same program observation. -/
public theorem lastPrefixOutput_original (root : Fin 4) :
    lastPrefixOutputs root = (lastPrefixes.get root).program.output := vectorOfFn_apply _ root
/-- The same initial raw pair retains its actual saved quarter-prefix fold construction. -/
private theorem firstRaw_original (root : Fin 4) : firstRaw root =
    Endpoint.folds canonical (firstPrefixes.get root).quadrant (firstPrefixes.get root).program
      canonicalHeads (firstPrefixOutputs root) := vectorOfFn_apply _ root
/-- The same terminal raw pair retains its actual independent saved quarter-prefix fold. -/
private theorem lastRaw_original (root : Fin 4) : lastRaw root =
    Endpoint.folds canonical (lastPrefixes.get root).quadrant (lastPrefixes.get root).program
      canonicalHeads (lastPrefixOutputs root) := vectorOfFn_apply _ root
/-- The initial raw geometric observation folds the same original prefix occurrence word. -/
public theorem firstRaw_geometric (root : Fin 4) : (firstRaw root).2 = RefinementProgram.geometricSum
    ((Endpoint.occurrences (firstPrefixes.get root).quadrant).map
      (Endpoint.program canonical (firstPrefixes.get root).program)) :=
  (congrArg Prod.snd (firstRaw_original root)).trans (Endpoint.folds_geometric _ _ _ _ _)
/-- The independent terminal geometric observation retains its original prefix occurrence word. -/
public theorem lastRaw_geometric (root : Fin 4) : (lastRaw root).2 = RefinementProgram.geometricSum
    ((Endpoint.occurrences (lastPrefixes.get root).quadrant).map
      (Endpoint.program canonical (lastPrefixes.get root).program)) :=
  (congrArg Prod.snd (lastRaw_original root)).trans (Endpoint.folds_geometric _ _ _ _ _)
/-- The same saved initial head fold retains its original prefix program inventory. -/
public theorem firstRaw_output (root : Fin 4) : (firstRaw root).1 = RefinementProgram.outputSum
    ((Endpoint.occurrences (firstPrefixes.get root).quadrant).map
      (Endpoint.program canonical (firstPrefixes.get root).program)) :=
  (congrArg Prod.fst (firstRaw_original root)).trans
    (Endpoint.folds_output _ _ _ _ _ canonicalHead_original (firstPrefixOutput_original root))
/-- The same saved terminal head fold retains its independent original prefix program inventory. -/
public theorem lastRaw_output (root : Fin 4) : (lastRaw root).1 = RefinementProgram.outputSum
    ((Endpoint.occurrences (lastPrefixes.get root).quadrant).map
      (Endpoint.program canonical (lastPrefixes.get root).program)) :=
  (congrArg Prod.fst (lastRaw_original root)).trans
    (Endpoint.folds_output _ _ _ _ _ canonicalHead_original (lastPrefixOutput_original root))
/-- Original cell admissions and actual endpoint primitives interpret the same retained whole normalized word.
The source rows and both saved whole observations stay unchanged. Genuine
physical cut incidence supplies the endpoint path, while each independent
source comparison keeps its full signed count. The initial discrepancy
and the original included-cut endpoint convention remain explicit.
-/
private def normalizedCanonicalMeaningAt (root : Fin 4) := CellPrograms.word_output_equivalent_of_prefixes
  (leaves.get root).length rfl canonical canonicalPeriod rfl Turning.point
  (fun index : Fin (leaves.get root).length =>
    ((geometry.get root).comparisons.get index).traversal.initial.direction)
  (fun index => ((Radial.segments.get root).get index).product)
  (normalizedCurves.get root) (normalizedCurve_endpoints root)
  (normalizedWhole.get root) (normalizedScans.get root) (normalizedPartitions.get root)
  (normalizedMatrices.get root) (normalizedRestricted.get root) (normalizedMinima.get root)
  (normalizedCells.get root)
  (fun index => congrArg (fun row => DependentVector.get row index)
    (DependentVector.ofFn_get (fun root : Fin 4 => CellPrograms.matrixRows (normalizedCells.get root)) root))
  (fun index => congrArg (fun row => DependentVector.get row index)
    (DependentVector.ofFn_get (fun root : Fin 4 => CellPrograms.restrictionRows (normalizedCells.get root)) root))
  (fun index => congrArg (fun row => DependentVector.get row index)
    (DependentVector.ofFn_get (fun root : Fin 4 => CellPrograms.minimumRows (normalizedCells.get root)) root))
  (normalizedPhysical.get root) (normalizedProjected.get root) (normalizedPrograms.get root)
  (fun index => congrArg (fun row => DependentVector.get row index)
    (DependentVector.ofFn_get (fun root : Fin 4 => CellPrograms.physicalRows (normalizedCells.get root)) root))
  (fun index => congrArg (fun row => DependentVector.get row index)
    (DependentVector.ofFn_get (fun root : Fin 4 => CellPrograms.programRows (normalizedCells.get root)) root))
  (normalizedPath root) (normalizedOccurrences.get root) (DependentVector.ofFn_get _ root)
  (normalizedGeometric root)
  ((vectorOfFn_apply _ root).trans (congrArg RefinementProgram.geometricSum (normalizedWord_table root)).symm)
  (firstPhases root) (lastPhases root) (firstPrefixes.get root) (lastPrefixes.get root)
  (firstPhases root).nonzero (lastPhases root).nonzero
  (congrArg Direction.value (Direction.ofPair_value (firstPhases root))).symm
  (congrArg Direction.value (Direction.ofPair_value (lastPhases root))).symm
  (firstRaw root) (lastRaw root) canonicalFolds (firstEndpoints root) (lastEndpoints root)
  (firstRaw_geometric root) (lastRaw_geometric root) rfl (vectorOfFn_apply _ root) (vectorOfFn_apply _ root)
  (normalizedHeads.get root)
  (fun index => congrArg (fun row => DependentVector.get row index)
    (DependentVector.ofFn_get (fun root : Fin 4 => CellPrograms.headRows (normalizedCells.get root)) root))
  canonicalHeads canonicalHead_original (firstPrefixOutputs root) (lastPrefixOutputs root)
  (firstPrefixOutput_original root) (lastPrefixOutput_original root)
  (Radial.normalizedOutput root) (normalizedOutput_table root)
  (firstRaw_output root) (lastRaw_output root) canonicalOutput_original
/-- Retain the four genuine completed normalized/canonical comparisons before any output adoption. -/
private def normalizedCanonicalMeanings := DependentVector.ofFn normalizedCanonicalMeaningAt
/-- The same transported normalized comparison keeps its original raw chord's actual initial direction. -/
private theorem normalizedScan_initial (root : Fin 4) (index : Fin (leaves.get root).length) :
    ((normalizedScans.get root).get index).traversal.initial.direction =
      ((geometry.get root).comparisons.get index).traversal.initial.direction :=
  (congrArg (fun actual : Comparison ((normalizedWhole.get root).get index).edge 1 =>
    actual.traversal.initial.direction) (normalizedScan_original root index)).trans
    ((Comparison.cast_initial_direction _ _).trans ((Radial.sourceRows.get root).get index).initial_eq)
/-- The complete signed normalized lift is the same retained original raw chord turn. -/
private theorem normalizedScan_turn (root : Fin 4) (index : Fin (leaves.get root).length) :
    ((normalizedScans.get root).get index).traversal.turn =
      ((geometry.get root).comparisons.get index).traversal.turn :=
  (congrArg (fun actual : Comparison ((normalizedWhole.get root).get index).edge 1 => actual.traversal.turn)
    (normalizedScan_original root index)).trans ((Comparison.cast_turn _ _).trans
      (((Radial.sourceRows.get root).get index).readings.2.1.trans
        ((Radial.segments.get root).get index).turn_eq))
/-- The same actual initial direction and full turn derive each independently computed signed crossing count. -/
private theorem normalizedScan_count (root : Fin 4) (index : Fin (leaves.get root).length) :
    ((normalizedScans.get root).get index).traversal.crossings =
      ((geometry.get root).comparisons.get index).traversal.crossings := by
  have actual := ((normalizedScans.get root).get index).traversal.final_winding
  rewrite [normalizedScan_initial, normalizedScan_turn] at actual
  exact actual.symm.trans ((geometry.get root).comparisons.get index).traversal.final_winding
/-- Actual original cover provenance derives the whole normalized count from the same physical scanner. -/
private theorem normalizedCount (root : Fin 4) :
    Primitive.wordCrossings (normalizedScans.get root) (Slope.positions.get root) =
      (scans.get root).traversal.crossings := by
  have word (entries : List (Fin (leaves.get root).length)) :
      entries.foldr (fun entry total => ((normalizedScans.get root).get entry).traversal.crossings + total) 0 =
        (entries.map (fun entry => ((geometry.get root).comparisons.get entry).traversal.crossings)).foldr
          Int.add 0 := by
    induction entries with
    | nil => rfl
    | cons entry remaining previous => exact congrArg₂ Int.add (normalizedScan_count root entry) previous
  have positionsOriginal : Slope.positions.get root = (geometry.get root).positions :=
    (show Slope.positions.get root = List.ofFn (fun index : Fin (leaves.get root).length => index) from
      DependentVector.ofFn_get _ root).trans (geometry.get root).positions_original.symm
  have actual := (geometry.get root).crossings (scans.get root) (scan_interval root)
    (DependentVector.ofFn_get _ root) (domains root)
  exact (Primitive.wordCrossings_eq _ _).trans ((word (Slope.positions.get root)).trans
    ((congrArg (fun entries => (entries.map (fun entry =>
      ((geometry.get root).comparisons.get entry).traversal.crossings)).foldr Int.add 0)
      positionsOriginal).trans actual))
/-- The same original normalized output has its genuine root endpoint discrepancy and full signed period reading. -/
private def normalizedScanMeaning (root : Fin 4) : Equivalence.NamedEquivalent
    (Radial.normalizedOutput root).name (readings root).name := by
  have actual := normalizedCanonicalMeanings.get root
  rewrite [normalizedCount] at actual
  exact Eq.mpr (congrArg (fun target : CoherentNamed =>
    Equivalence.NamedEquivalent (Radial.normalizedOutput root).name target.name) (vectorOfFn_apply _ root)) actual
/-- Retain the actual four source/canonical comparisons without suppressing their distinct initial anchors. -/
public def normalizedScanMeanings := DependentVector.ofFn normalizedScanMeaning
/-- The same nonlinear physical frame sources reach their actual scanner's canonical endpoint-period readings. -/
@[expose] public def physicalCanonicalMeanings := DependentVector.ofFn fun root : Fin 4 =>
  (Radial.physicalNormalizedMeanings.get root).trans (normalizedScanMeanings.get root)
end Anchors

end Chords

end Sources

end Traces

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
