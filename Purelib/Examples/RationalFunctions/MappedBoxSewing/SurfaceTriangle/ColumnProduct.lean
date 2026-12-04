module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Column
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.ColumnGeometry

import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularDiagonalSources

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.CurvesBoundaryWord

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle.Calibration

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchorsSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Cycle
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Relative

import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Topology.Chain.PathBoundary
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Data.Gaussian.Basic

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

/-- The complete original constant horizontal phase scan has the same actual initial and terminal direction. -/
private theorem stationary_endpoints : (Traces.Sources.scans.get 0).traversal.terminal.direction =
    (Traces.Sources.scans.get 0).traversal.initial.direction := by
  apply Sample.direction_eq_of_source_eq
  have first := congrArg Interval.Bounds.lower (Traces.Sources.scan_interval 0)
  have last := congrArg Interval.Bounds.upper (Traces.Sources.scan_interval 0)
  exact (congrArg (Path.value (Traces.retained.get 0).outputPrepared.edge (1 : Rational)) last).trans
    ((first_phase 1 (by decide) (by decide)).trans
      ((first_phase 0 (by decide) (by decide)).symm.trans
        (congrArg (Path.value (Traces.retained.get 0).outputPrepared.edge (1 : Rational)) first).symm))

/-- The retained phase occurrences meet in geometric order, including the constant corner intervals. -/
private theorem phase_meets (index : Fin 6) : (phase index).traversal.terminal.direction =
    (phase (JacobianTriangle.successor index)).traversal.initial.direction := by
  rcases (by decide : ∀ selected : Fin 6,
    selected = 0 ∨ selected = 1 ∨ selected = 2 ∨ selected = 3 ∨ selected = 4 ∨ selected = 5) index with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact stationary_endpoints
  · exact Anchors.Sewing.scan_meets 0
  · exact Anchors.Sewing.scan_meets 1
  · exact Anchors.Sewing.scan_meets 2
  · exact Anchors.Sewing.scan_meets 3
  · exact stationary_endpoints

/-- The same six original phase scans form a closed endpoint path without a supplied closure or winding count. -/
private theorem phase_path : PathBoundary.PathEndpoints
    (fun index : Fin 6 => (phase index).traversal.initial.direction)
    (fun index : Fin 6 => (phase index).traversal.terminal.direction) JacobianTriangle.word
    (phase 0).traversal.initial.direction (phase 0).traversal.initial.direction := by
  refine .cons (PathBoundary.PathEndpoints.castStart (phase_meets 0).symm ?_)
  refine .cons (PathBoundary.PathEndpoints.castStart (phase_meets 1).symm ?_)
  refine .cons (PathBoundary.PathEndpoints.castStart (phase_meets 2).symm ?_)
  refine .cons (PathBoundary.PathEndpoints.castStart (phase_meets 3).symm ?_)
  refine .cons (PathBoundary.PathEndpoints.castStart (phase_meets 4).symm ?_)
  refine .cons (PathBoundary.PathEndpoints.castStart (phase_meets 5).symm ?_)
  exact .nil (phase 0).traversal.initial.direction

/-- The six-phase crossing fold is zero by the genuine filled lift and chronological endpoint telescope. -/
private theorem phase_crossings :
    (JacobianTriangle.word.map fun index => (phase index).traversal.crossings).foldl Int.add 0 = 0 := by
  have original := Comparison.sum_initial_compose_turn phase (by decide) JacobianTriangle.word phase_path
  have count := Lifted.compose_left_cancel _ _ _ original
  have turn := phase_turn.symm.trans count
  exact (congrArg (fun value : Lifted (1 : Rational) => value.winding) turn).symm

/-- The same original pointwise first-column norm is strictly positive, including every axis endpoint. -/
private theorem norm_positive (index : Fin 6) (time : Rational) :
    0 < (1 + (nativePoint index time).y ^ 2) ^ 2 := by
  have positive : 0 < 1 + (nativePoint index time).y ^ 2 :=
    (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1)
      (Arithmetic.sq_nonneg_direct (nativePoint index time).y)).trans_eq (by ring1)
  exact Arithmetic.exact_rational_sq_pos positive.ne'

/-- The product factor keeps the original physical clearing and genuine nonzero first-column norm separately. -/
private abbrev productFactor (index : Fin 6) (time : Rational) : Rational :=
  clearing index time / (1 + (nativePoint index time).y ^ 2) ^ 2

/-- Both actual geometric clearings make the complete retained product factor positive. -/
private theorem product_positive (index : Fin 6) (time : Rational) : 0 < productFactor index time :=
  Field.div_pos_direct (clearing_positive index time) (norm_positive index time)

/-- The retained phase and pointwise coframe multiply to the original physical Jacobian image at every occurrence.

This is the same original scalar frame-product identity on each actual
point and ray, with its physical clearing and nonzero column norm. No
turn, cut crossing or source-output identity is used to obtain it.
-/
private theorem product_value (index : Fin 6) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.value ((whole.get index).edges 1) 1 time = Pair.scale (productFactor index time)
      (Path.value (Traces.retained.get (phaseIndex index)).outputPrepared.edge 1 time *
        Path.value ((Coframe.Triangle.whole index).edges 1) 1 time) := by
  let point := nativePoint index time
  let ray := Coframe.Triangle.inputRay index time
  let image : Pair Rational 1 :=
    ⟨(1 - point.y ^ 2) * ray.x - 2 * (1 + point.x) * point.y * ray.y,
      2 * point.y * ray.x + 2 * (1 + point.x) * ray.y⟩
  have original := PhysicalSources.Relative.product_position_scalar point.x point.y ray.x ray.y
  have product : Path.value (Traces.retained.get (phaseIndex index)).outputPrepared.edge 1 time *
      Path.value ((Coframe.Triangle.whole index).edges 1) 1 time =
      Pair.scale ((1 + point.y ^ 2) ^ 2) image := by
    rewrite [phase_value index time lower upper, coframe_value index time]
    apply Eq.trans ?_ original
    apply congrArg (fun value : Pair Rational 1 => (⟨1 - point.y ^ 2, 2 * point.y⟩ : Pair Rational 1) * value)
    apply Pair.ext
    · rfl
    · change 0 * ray.x + _ = _
      ring1
  have scaled := congrArg (Pair.scale (productFactor index time)) product
  rewrite [Pair.scale_scale] at scaled
  have canceled : productFactor index time * (1 + point.y ^ 2) ^ 2 = clearing index time :=
    Fraction.Field.div_mul_cancel_of_ne _ _ (norm_positive index time).ne'
  rewrite [canceled] at scaled
  apply Eq.trans (physical_value index time)
  apply Eq.trans ?_ scaled.symm
  apply congrArg (Pair.scale (clearing index time))
  apply Pair.ext
  · change _ * ray.x + -(_ * _) * ray.y = _
    ring1
  · rfl

/-- The normalized comparison is the original saved pointwise-coframe terminal scan. -/
private abbrev normalized (index : Fin 6) := (Coframe.Triangle.whole index).comparisons.get 1

/-- The physical comparison is selected from its independently retained original comparison bank. -/
private abbrev physical (index : Fin 6) := (compared.get index).get 1

/-- All three independently retained occurrence scans use the same actual complete unit interval. -/
private theorem intervals (index : Fin 6) : (normalized index).interval = (phase index).interval ∧
    (physical index).interval = (phase index).interval := by
  have phaseUnit := Traces.Sources.scan_interval (phaseIndex index)
  constructor
  · exact (Traces.Sources.interval_original (normalized index).interval.valid
      (Coframe.Triangle.comparison_interval index 1).1
      (Coframe.Triangle.comparison_interval index 1).2).trans phaseUnit.symm
  · have first := (physical index).start_eq
    have last := (physical index).stop_eq
    exact (Traces.Sources.interval_original (physical index).interval.valid
      (first.trans ((whole.get index).unit 1).1)
      (last.trans ((whole.get index).unit 1).2)).trans phaseUnit.symm

/-- The local product law keeps both endpoint quarter corrections and branch carries for each occurrence. -/
private theorem product_turn (index : Fin 6) :
    Lifted.compose (phase index).traversal.turn (normalized index).traversal.turn =
      (physical index).traversal.turn := by
  have proper : (phase index).interval.lower < (phase index).interval.upper := by
    rewrite [Traces.Sources.scan_interval]; decide
  exact (phase index).quadratic_product_turn (normalized index) (physical index)
    (intervals index).1 (intervals index).2 proper (productFactor index)
    (fun time _ => product_positive index time) (fun time inside => by
      rewrite [Traces.Sources.scan_interval] at inside
      exact product_value index time inside.1 inside.2)

/-- The complete ordered physical lifted word is the product of its retained phase and pointwise-coframe words.

Each local product includes its actual endpoint corrections. The finite
lifted sum law combines those complete operands in their original order;
no source word is permuted and no moving individual lift is set to zero.
-/
private theorem product_word :
    Lifted.sum (by decide) (fun index => (physical index).traversal.turn) JacobianTriangle.word =
      Lifted.compose
        (Lifted.sum (by decide) (fun index => (phase index).traversal.turn) JacobianTriangle.word)
        (Lifted.sum (by decide) (fun index => (normalized index).traversal.turn) JacobianTriangle.word) :=
  (Lifted.sum_congr (by decide) JacobianTriangle.word
    (fun index => (physical index).traversal.turn)
    (fun index => Lifted.compose (phase index).traversal.turn (normalized index).traversal.turn)
    (fun index _ => (product_turn index).symm)).trans
      (Lifted.sum_compose (by decide) (fun index => (phase index).traversal.turn)
        (fun index => (normalized index).traversal.turn) JacobianTriangle.word)

/-- The physical six-word has one full lifted turn from its column filling and independent coframe geometry. -/
private theorem physical_turn :
    Lifted.sum (by decide) (fun index => (physical index).traversal.turn) JacobianTriangle.word =
      Lifted.fullTurn (by decide) := by
  have original := product_word
  rewrite [phase_turn, Coframe.Triangle.terminal_turn, Lifted.zero_compose] at original
  exact original

/-- The chronological endpoint path reads one whole crossing after the independent product calibration. -/
private theorem physical_crossings :
    (JacobianTriangle.word.map fun index => (physical index).traversal.crossings).foldl Int.add 0 = 1 := by
  have original := Comparison.sum_initial_compose_turn physical (by decide) JacobianTriangle.word
    Curves.Perimeter.Word.closed_path
  have count := Lifted.compose_left_cancel _ _ _ original
  have turn := physical_turn.symm.trans count
  exact (congrArg (fun value : Lifted (1 : Rational) => value.winding) turn).symm

/-- The original raw quarter-phase telescope closes only after the actual physical boundary is proved closed. -/
private theorem physical_raw :
    (JacobianTriangle.word.map fun index => ((whole.get index).edges 1).doubledWinding).foldl Int.add 0 = 4 :=
  (Comparison.closed_sum_raw physical JacobianTriangle.word Curves.Perimeter.Word.closed_path).trans
    ((congrArg (fun count : Int => 4 * count) physical_crossings).trans (by decide))

/-- Each retained local product preserves its complete independent endpoint carry correction. -/
private theorem product_crossings (index : Fin 6) :
    (physical index).traversal.crossings = (phase index).traversal.crossings +
      (normalized index).traversal.crossings +
      Direction.carry (by decide) (phase index).traversal.terminal.direction
        (normalized index).traversal.terminal.direction -
      Direction.carry (by decide) (phase index).traversal.initial.direction
        (normalized index).traversal.initial.direction := by
  have proper : (phase index).interval.lower < (phase index).interval.upper := by
    rewrite [Traces.Sources.scan_interval]; decide
  exact (phase index).quadratic_product_crossings (normalized index) (physical index)
    (intervals index).1 (intervals index).2 proper (productFactor index)
    (fun time _ => product_positive index time) (fun time inside => by
      rewrite [Traces.Sources.scan_interval] at inside
      exact product_value index time inside.1 inside.2)

/-- The same coframe terminal samples meet by the original pointwise field incidence at their genuine endpoints. -/
private theorem normalized_meets (index : Fin 6) : (normalized index).traversal.terminal.direction =
    (normalized (JacobianTriangle.successor index)).traversal.initial.direction := by
  apply Sample.direction_eq_of_source_eq
  have lastTime := (Coframe.Triangle.comparison_interval index 1).2
  have firstTime := (Coframe.Triangle.comparison_interval (JacobianTriangle.successor index) 1).1
  apply (congrArg (Path.value ((Coframe.Triangle.whole index).edges 1) (1 : Rational)) lastTime).trans
  apply Eq.trans ?_ (congrArg
    (Path.value ((Coframe.Triangle.whole (JacobianTriangle.successor index)).edges 1) (1 : Rational))
    firstTime).symm
  have first := (Coframe.Triangle.whole (JacobianTriangle.successor index)).value 1 0
  have last := (Coframe.Triangle.whole index).value 1 1
  rewrite [DiagonalSources.terminal_parameter] at first last
  exact last.trans ((congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1))
    (Coframe.Triangle.field_reflected index 1).symm).trans first.symm)

/-- The original coframe sample path closes through its true pointwise metric incidence without any count premise. -/
private theorem normalized_path : PathBoundary.PathEndpoints
    (fun index : Fin 6 => (normalized index).traversal.initial.direction)
    (fun index : Fin 6 => (normalized index).traversal.terminal.direction) JacobianTriangle.word
    (normalized 0).traversal.initial.direction (normalized 0).traversal.initial.direction := by
  refine .cons (PathBoundary.PathEndpoints.castStart (normalized_meets 0).symm ?_)
  refine .cons (PathBoundary.PathEndpoints.castStart (normalized_meets 1).symm ?_)
  refine .cons (PathBoundary.PathEndpoints.castStart (normalized_meets 2).symm ?_)
  refine .cons (PathBoundary.PathEndpoints.castStart (normalized_meets 3).symm ?_)
  refine .cons (PathBoundary.PathEndpoints.castStart (normalized_meets 4).symm ?_)
  refine .cons (PathBoundary.PathEndpoints.castStart (normalized_meets 5).symm ?_)
  exact .nil (normalized 0).traversal.initial.direction

/-- The whole ordered product telescopes its genuine local carries to the two original outer carry operands. -/
private theorem product_carries :
    (JacobianTriangle.word.map fun index => (physical index).traversal.crossings).foldl Int.add 0 =
      (JacobianTriangle.word.map fun index => (phase index).traversal.crossings).foldl Int.add 0 +
      (JacobianTriangle.word.map fun index => (normalized index).traversal.crossings).foldl Int.add 0 +
      Direction.carry (by decide) (phase 0).traversal.initial.direction
        (normalized 0).traversal.initial.direction -
      Direction.carry (by decide) (phase 0).traversal.initial.direction
        (normalized 0).traversal.initial.direction :=
  Comparison.sum_product_crossings_of_paths phase normalized normalized physical (by decide)
    product_crossings JacobianTriangle.word phase_path normalized_path


end Column

end

end Jacobian.Boundary.SurfaceReference.Triangle

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
