module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.PerimeterGeometryTurns

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.InterpolationStrips
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.InterpolationFilling
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.InterpolationStripsPhaseReadings

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Perimeter

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.BoundaryWord

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Crossings

import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference

import Purelib.Geometry.Rational.Polygon.Turning.Realization
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Angular
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Data.Rat.Interval.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
import Purelib.Data.List.Path
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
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
namespace Jacobian.Boundary.SurfaceReference.NativeFrame.Interpolation.Strips

open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Polygon.Turning
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.List
open Traces.Sources.Chords.Anchors

/-- The same retained phase edge has its full affine endpoint formula at every original parameter. -/
private theorem phase_affine (index : Fin count) (time : Rational) :
    Path.value (phaseEdges.get index) 1 time =
      let first := Path.value (phaseEdges.get index) 1 0
      let last := Path.value (phaseEdges.get index) 1 1
      (⟨first.re + time * (last.re - first.re), first.im + time * (last.im - first.im)⟩ : Pair Rational 1) := by
  rewrite [phase_edge_original]
  exact BoundaryWord.forward.edge_affine (entry index) time

/-- The genuine admitted Arc entry determines the positive determinant of its same original affine edge. -/
private theorem phase_cross_pos (index : Fin count) :
    0 < (Path.value (phaseEdges.get index) 1 0).re * (Path.value (phaseEdges.get index) 1 1).im -
      (Path.value (phaseEdges.get index) 1 0).im * (Path.value (phaseEdges.get index) 1 1).re := by
  rewrite [phase_edge_original]
  exact BoundaryWord.forward.edge_cross_pos
    (fun step member => ((BoundaryWord.arcs.forward.get BoundaryWord.seamCell).admitted step member).2)
    (entry index)

/-- The actual raw western scan keeps the full phase-edge displacement despite its negative-axis action.

The same two independent comparisons and endpoint normalizations remain
retained. The constant factor includes the genuine positive base clearing
payment and the raw minus-one action; the south action on the right edge
and all open-cut crossing carries remain distinct.
-/
private theorem west_raw_turn (index : Fin count) :
    (((whole.get 0).get index).comparisons.get 3).traversal.turn =
      (phaseComparisons.get index).traversal.turn := by
  let first := Path.value (phaseEdges.get index) 1 0
  let last := Path.value (phaseEdges.get index) 1 1
  let start : Canonical := ⟨first.re, first.im⟩
  let finish : Canonical := ⟨last.re, last.im⟩
  have real (time : Rational) : (phaseEdges.get index).realPart.eval time =
      start.re + time * (finish.re - start.re) :=
    congrArg (fun value : Pair Rational 1 => value.re) (phase_affine index time)
  have imaginary (time : Rational) : (phaseEdges.get index).imagPart.eval time =
      start.im + time * (finish.im - start.im) :=
    congrArg (fun value : Pair Rational 1 => value.im) (phase_affine index time)
  let factor : Pair Rational 1 := ⟨-westFactors.1, 0⟩
  have nonzero : factor ≠ 0 := by
    intro zero
    have real := congrArg (fun value : Pair Rational 1 => value.re) zero
    change -westFactors.1 = 0 at real
    have opposite := congrArg (fun value : Rational => -value) real
    rewrite [neg_neg, neg_zero] at opposite
    exact west_positive.1.ne' opposite
  have multiple (time : Rational) : Path.value (((whole.get 0).get index).edges 3) 1 time =
      factor * Path.value (phaseEdges.get index) 1 time := by
    apply (west_raw index time).trans
    apply Pair.ext
    all_goals dsimp only [Pair.scale, Pair.mul_re, Pair.mul_im, factor]
    all_goals ring1
  exact Path.Winding.Comparison.turn_eq_of_multiply_affine (phaseComparisons.get index)
    (((whole.get 0).get index).comparisons.get 3) start finish real imaginary
    (phase_parameters index).1 (phase_parameters index).2
    (((whole.get 0).get index).unit 3).1 (((whole.get 0).get index).unit 3).2
    factor nonzero multiple (phase_cross_pos index)

/-- Every actual western raw edge has the same full displacement as its retained eastern raw counterpart.

The retained east comparison uses its own positive base clearing factor.
Only complete lifted turns are compared; both independent cut counts and
all original endpoint carries stay in their original scanner records.
-/
private theorem raw_pair_turn (index : Fin count) :
    (((whole.get 0).get index).comparisons.get 3).traversal.turn =
      (((whole.get 1).get index).comparisons.get 3).traversal.turn :=
  (west_raw_turn index).trans (east_readings index 3 (.inr rfl)).2.1.symm

/-- The same retained western raw strip fold reads the original full phase displacement. -/
private theorem west_raw_fold : stripFold 0 3 = phaseTurn := by
  have each := Lifted.sum_congr common.positive (List.ofFn id)
    (fun index => stripTurn 0 index 3) (fun index => stripTurn 1 index 1)
    (fun index _ => (west_raw_turn index).trans (east_readings index 1 (.inl rfl)).2.1.symm)
  exact each.trans east_fold_turn

/-- The same retained eastern raw strip fold reads the original full phase displacement. -/
private theorem east_raw_fold : stripFold 1 3 = phaseTurn := by
  have each := Lifted.sum_congr common.positive (List.ofFn id)
    (fun index => stripTurn 1 index 3) (fun index => stripTurn 1 index 1)
    (fun index _ => (east_readings index 3 (.inr rfl)).2.1.trans
      (east_readings index 1 (.inl rfl)).2.1.symm)
  exact each.trans east_fold_turn

end Jacobian.Boundary.SurfaceReference.NativeFrame.Interpolation.Strips

namespace Jacobian.Boundary.SurfaceReference.NativeFrame.Perimeter

open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Traces.Sources.Chords

/-- Both genuine raw strip displacement folds cancel in their retained signed full-lift residual. -/
private theorem raw_residual_native : rawResidual = rawTurns.1 := by
  change Lifted.compose rawTurns.1
    (Lifted.compose (Interpolation.stripFold 0 3).inverse (Interpolation.stripFold 1 3)) = _
  rewrite [Interpolation.Strips.west_raw_fold, Interpolation.Strips.east_raw_fold,
    Lifted.inverse_compose, Lifted.compose_zero]
  rfl

/-- The same original native ten-occurrence refinement has its actual retained raw-eight full turn. -/
public theorem whole_raw_native : whole.2.turn = Interpolation.nativeFold 3 :=
  whole_residual.trans raw_residual_native

/-- True closed-path geometry reads the original ten-word count from the same full raw-eight displacement. -/
private theorem charge_raw_native : whole.2.crossings = (Interpolation.nativeFold 3).winding :=
  charge_residual.trans (congrArg Lifted.winding raw_residual_native)

/-- The same completed native source controller reads its true raw-eight displacement with the original period.

Actual west and east raw-strip full turns cancel by their retained affine
geometry and both independent scans. The original ten programmes, complete
endpoint observations, period fold and source controller remain unchanged;
nominal developed, interior and curvature correspondences are additional.
-/
private def source_raw_native : NamedEquivalent output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact ((Interpolation.nativeFold 3).winding : Canonical))
      Anchors.canonicalFolds.1).name :=
  Eq.ndrec (motive := fun count : Int => NamedEquivalent output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) Anchors.canonicalFolds.1).name)
      source_period charge_raw_native

end Jacobian.Boundary.SurfaceReference.NativeFrame.Perimeter

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
