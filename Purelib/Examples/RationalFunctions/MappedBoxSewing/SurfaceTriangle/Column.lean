module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularDiagonalSources

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources.Curvature

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Cycle

public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
public import Purelib.RationalFunctions.Curve.Turning
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled
public import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Affine
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
public import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Data.Gaussian.Basic
public import Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter.JacobianTriangle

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

section

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Cast
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Coframe.Triangle.Angular
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Topology.Chain
open Purelib.Geometry.Rational.Plane.Turn.Path (Sample)

namespace Column

open Traces.Sources.Chords

attribute [local irreducible] Jacobian.contractions Jacobian.prepared Jacobian.Cycle.fillings
  Traces.Sources.scans Traces.retained

/-- The retained column contraction has the original right-side endpoints of the native triangle. -/
private theorem endpoints : Jacobian.starts.get 1 = (⟨1, 0⟩ : Canonical) ∧
    Jacobian.finishes.get 1 = (⟨1, 1⟩ : Canonical) := by
  constructor
  · apply Canonical.ext <;> decide
  · apply Canonical.ext <;> decide

/-- The retained first connector samples the original horizontal native side. -/
private theorem first_point (time : Rational) :
    Affine.line (⟨0, 0⟩ : Canonical) (Jacobian.starts.get 1 - ⟨0, 0⟩) time = ⟨time, 0⟩ := by
  rewrite [endpoints.1]
  apply Canonical.ext
  all_goals
    dsimp only [Affine.line]
    simp only [Canonical.add_re, Canonical.add_im, Canonical.sub_re, Canonical.sub_im,
      Canonical.mul_re, Canonical.mul_im, ofCoordinate_re, ofCoordinate_im]
    ring1

/-- The retained top connector samples the original diagonal native side in its true radial parameter. -/
private theorem top_point (time : Rational) :
    Affine.line (⟨0, 0⟩ : Canonical) (Jacobian.finishes.get 1 - ⟨0, 0⟩) time = ⟨time, time⟩ := by
  rewrite [endpoints.2]
  apply Canonical.ext
  all_goals
    dsimp only [Affine.line]
    simp only [Canonical.add_re, Canonical.add_im, Canonical.sub_re, Canonical.sub_im,
      Canonical.mul_re, Canonical.mul_im, ofCoordinate_re, ofCoordinate_im]
    ring1

/-- The original horizontal phase curve reads the same fixed positive real vector throughout its interval. -/
public theorem first_phase (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.value (Traces.retained.get 0).output.outputPrepared.edge 1 time = (⟨1, 0⟩ : Pair Rational 1) := by
  have point := congrArg (fun curve => curve.point time) (Traces.output_curve_original 0)
  have actual := (PhysicalSources.Relative.frame_scan_value 0 time lower upper).trans
    (congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Pair Rational 1))
      (point.trans (Traces.point_value 0 time lower upper)))
  change Path.value (Traces.retained.get 0).output.outputPrepared.edge 1 time =
    (⟨1 - (0 : Rational) ^ 2, 2 * 0⟩ : Pair Rational 1) at actual
  exact actual.trans (by apply Pair.ext <;> decide)

/-- The same retained first scan has the original horizontal phase and its actual positive clearing square. -/
private theorem first_scaled (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.value (Jacobian.Cycle.firstEdges.get 1) 1 time =
      Pair.scale (Jacobian.Cycle.square 1 ⟨time, 0⟩)
        (Path.value (Traces.retained.get 0).output.outputPrepared.edge 1 time) := by
  rewrite [Jacobian.Cycle.first_scaled, first_point, first_phase time lower upper]
  apply congrArg (Pair.scale _)
  apply Pair.ext
  · change 1 - (0 : Rational) ^ 2 = 1; decide
  · change 2 * (0 : Rational) = 0; decide

/-- The retained top scan has the original descending phase and its own actual reflected clearing square. -/
private theorem top_scaled (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.value (Jacobian.Cycle.topEdges.get 1) 1 time =
      Pair.scale (Jacobian.Cycle.square 1 ⟨1 - time, 1⟩)
        (Path.value (Traces.retained.get 3).output.outputPrepared.edge 1 time) := by
  have original := Jacobian.Cycle.top_scaled 1 (1 - time)
  have reverse : (1 : Rational) - (1 - time) = time := by ring1
  rewrite [reverse, top_point] at original
  rewrite [original, DiagonalSources.phase_value time lower upper]
  rfl

/-- Both original first-side scans retain the same complete unit interval. -/
private theorem first_interval : (Jacobian.Cycle.firstScans.get 1).interval =
    (Traces.Sources.scans.get 0).interval := by
  exact ((Traces.Sources.interval_original (Jacobian.Cycle.firstScans.get 1).interval.valid
    ((Jacobian.Cycle.firstScans.get 1).start_eq.trans (Jacobian.Cycle.first_unit 1).1)
    ((Jacobian.Cycle.firstScans.get 1).stop_eq.trans (Jacobian.Cycle.first_unit 1).2))).trans
      (Traces.Sources.scan_interval 0).symm

/-- Both original diagonal-side scans retain the same complete unit interval. -/
private theorem top_interval : (Jacobian.Cycle.topScans.get 1).interval =
    (Traces.Sources.scans.get 3).interval := by
  exact ((Traces.Sources.interval_original (Jacobian.Cycle.topScans.get 1).interval.valid
    ((Jacobian.Cycle.topScans.get 1).start_eq.trans (Jacobian.Cycle.top_unit 1).1)
    ((Jacobian.Cycle.topScans.get 1).stop_eq.trans (Jacobian.Cycle.top_unit 1).2))).trans
      (Traces.Sources.scan_interval 3).symm

/-- Positive whole-curve scaling transports the entire first lift, including its actual endpoint directions. -/
private theorem first_turn : (Jacobian.Cycle.firstScans.get 1).traversal.turn =
    (Traces.Sources.scans.get 0).traversal.turn := by
  have proper : (Traces.Sources.scans.get 0).interval.lower <
      (Traces.Sources.scans.get 0).interval.upper := by
    rewrite [Traces.Sources.scan_interval]; decide
  apply ((Traces.Sources.scans.get 0).similarity_readings (Jacobian.Cycle.firstScans.get 1)
    first_interval proper (1 : Pair Rational 1) (by decide)
    (fun time => Jacobian.Cycle.square 1 ⟨time, 0⟩)
    (fun time _ => Jacobian.Cycle.square_positive 1 ⟨time, 0⟩) ?_).1
  intro time inside
  rewrite [Traces.Sources.scan_interval] at inside
  rewrite [first_scaled time inside.1 inside.2]
  apply congrArg (Pair.scale _)
  apply Pair.ext <;> simp only [Pair.mul_re, Pair.mul_im, Pair.one_re, Pair.one_im] <;> ring1

/-- Positive whole-curve scaling transports the complete reversed-diagonal lift and retains both quarter endpoints. -/
private theorem top_turn : (Jacobian.Cycle.topScans.get 1).traversal.turn =
    (Traces.Sources.scans.get 3).traversal.turn := by
  have proper : (Traces.Sources.scans.get 3).interval.lower <
      (Traces.Sources.scans.get 3).interval.upper := by
    rewrite [Traces.Sources.scan_interval]; decide
  apply ((Traces.Sources.scans.get 3).similarity_readings (Jacobian.Cycle.topScans.get 1)
    top_interval proper (1 : Pair Rational 1) (by decide)
    (fun time => Jacobian.Cycle.square 1 ⟨1 - time, 1⟩)
    (fun time _ => Jacobian.Cycle.square_positive 1 ⟨1 - time, 1⟩) ?_).1
  intro time inside
  rewrite [Traces.Sources.scan_interval] at inside
  rewrite [top_scaled time inside.1 inside.2]
  apply congrArg (Pair.scale _)
  apply Pair.ext <;> simp only [Pair.mul_re, Pair.mul_im, Pair.one_re, Pair.one_im] <;> ring1

/-- The same original filled triangle relates its three active phase scans to its retained collapsed raw scan.

Every preparation, mesh, side code, slot, comparison and reversal is the
original saved operand. The finite filling theorem derives the relation;
no phase turn, crossing count or total angle is supplied.
-/
private theorem filled_turn :
    Lifted.compose (Jacobian.Cycle.firstScans.get 1).traversal.turn
      (Lifted.compose (Jacobian.terminalScans.get 1).traversal.turn
        (Jacobian.Cycle.topScans.get 1).traversal.turn) =
      (Jacobian.Cycle.rawScans.get 1).traversal.turn :=
  Grid.Filled.connector_turn (Jacobian.Cycle.fillings.get 1) Jacobian.Cycle.proper
    (Jacobian.prepared.get 1).property
    (Jacobian.Cycle.decompositions.get 1) (Jacobian.Cycle.decomposition_original 1)
    (Jacobian.Cycle.codes.get 1) (Jacobian.Cycle.codes_original 1)
    (Jacobian.Cycle.slots.get 1) (Jacobian.Cycle.slots_selected 1)
    (Jacobian.Cycle.firstScans.get 1) (Jacobian.terminalScans.get 1)
    (Jacobian.Cycle.topScans.get 1) (Jacobian.Cycle.rawScans.get 1) (Jacobian.Cycle.backward.get 1)
    (Jacobian.Cycle.first_unit 1) (Jacobian.terminal_unit 1) (Jacobian.Cycle.top_unit 1)
    (Jacobian.Cycle.raw_unit 1) (Jacobian.Cycle.first_value 1) (Jacobian.Cycle.right_value 1)
    (Jacobian.Cycle.top_value 1) (Jacobian.Cycle.left_value 1) (Jacobian.Cycle.backward_original 1)

/-- The three active original phase lifts cancel through their same retained triangle filling and collapsed base ray. -/
private theorem active_turn :
    Lifted.compose (Traces.Sources.scans.get 0).traversal.turn
      (Lifted.compose (Traces.Sources.scans.get 1).traversal.turn
        (Traces.Sources.scans.get 3).traversal.turn) = Lifted.zero (by decide) := by
  have original := filled_turn
  rewrite [first_turn, top_turn, ← (Jacobian.terminal_readings 1).2.2.1,
    Jacobian.Cycle.raw_turn_zero] at original
  exact original

/-- The six geometric phase occurrences select the original side and constant-vertex Trace comparisons.

This is an occurrence readback of the saved four-scan bank. It makes no
identification or permutation of any source programme word.
-/
public abbrev phaseIndex (index : Fin 6) : Fin 4 :=
  (VectorData.cons 0 (.cons 0 (.cons 1 (.cons 2 (.cons 3 (.cons 0 .nil)))))).get index

/-- The phase comparison at each occurrence is the same supplied original Trace comparison. -/
public abbrev phase (index : Fin 6) := Traces.Sources.scans.get (phaseIndex index)

/-- The original top horizontal side has the constant actual positive imaginary first-column value. -/
private theorem top_phase (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.value (Traces.retained.get 2).output.outputPrepared.edge 1 time = (⟨0, 2⟩ : Pair Rational 1) := by
  have point := congrArg (fun curve => curve.point time) (Traces.output_curve_original 2)
  have actual := (PhysicalSources.Relative.frame_scan_value 2 time lower upper).trans
    (congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Pair Rational 1))
      (point.trans (Traces.point_value 2 time lower upper)))
  change Path.value (Traces.retained.get 2).output.outputPrepared.edge 1 time =
    (⟨1 - (1 : Rational) ^ 2, 2 * 1⟩ : Pair Rational 1) at actual
  exact actual.trans (by apply Pair.ext <;> decide)

/-- The original horizontal phase scan has zero complete lift because its whole curve is a positive constant ray. -/
private theorem first_stationary : (Traces.Sources.scans.get 0).traversal.turn = Lifted.zero (by decide) := by
  apply (Traces.Sources.scans.get 0).turn_of_positive_ray ⟨1, 0⟩ (fun _ => 1)
    (fun _ _ => by decide)
  intro time inside
  rewrite [Traces.Sources.scan_interval] at inside
  exact (first_phase time inside.1 inside.2).trans (Pair.scale_one _).symm

/-- The original constant imaginary corner phase has zero complete lift with its true axis endpoint preserved. -/
private theorem top_stationary : (Traces.Sources.scans.get 2).traversal.turn = Lifted.zero (by decide) := by
  apply (Traces.Sources.scans.get 2).turn_of_positive_ray ⟨0, 2⟩ (fun _ => 1)
    (fun _ _ => by decide)
  intro time inside
  rewrite [Traces.Sources.scan_interval] at inside
  exact (top_phase time inside.1 inside.2).trans (Pair.scale_one _).symm

/-- The original geometric phase lifts cancel through the same triangle filling and constant corner curves. -/
public theorem phase_turn : Lifted.sum (by decide) (fun index => (phase index).traversal.turn)
    JacobianTriangle.word = Lifted.zero (by decide) := by
  change Lifted.compose (Traces.Sources.scans.get 0).traversal.turn
    (Lifted.compose (Traces.Sources.scans.get 0).traversal.turn
      (Lifted.compose (Traces.Sources.scans.get 1).traversal.turn
        (Lifted.compose (Traces.Sources.scans.get 2).traversal.turn
          (Lifted.compose (Traces.Sources.scans.get 3).traversal.turn
            (Lifted.compose (Traces.Sources.scans.get 0).traversal.turn (Lifted.zero (by decide))))))) = _
  rewrite [first_stationary, top_stationary, Lifted.zero_compose, Lifted.zero_compose,
    Lifted.zero_compose, Lifted.zero_compose, Lifted.compose_zero]
  have retained := active_turn
  rewrite [first_stationary, Lifted.zero_compose] at retained
  exact retained

end Column

end

end Jacobian.Boundary.SurfaceReference.Triangle

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
