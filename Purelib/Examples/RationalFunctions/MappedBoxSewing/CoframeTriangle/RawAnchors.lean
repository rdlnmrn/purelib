module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle.Raw

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle.Calibration

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeScans

import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
public import Purelib.RationalFunctions.Curve.Turning
import Purelib.Algebra.Quadratic.Pair.Scale
public import Purelib.Data.Rat.Interval.Basic
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Gram
public import Purelib.Geometry.Plane.Point.Basic
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
public import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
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

namespace Coframe.Triangle.Raw.Anchors

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Jacobian.Boundary
open PhysicalSources.Relative

/-- The original e1, e2 and diagonal(-1,-1) anchors retain their true old reference-line indices. -/
@[expose] public def codes : VectorData (Fin 4) 3 := .cons 0 (.cons 1 (.cons 3 .nil))

/-- Every original coframe ray equals its selected old reference line's genuine initial point. -/
private theorem ray_original (position : Fin 3) :
    (⟨(sourceRay position).x, (sourceRay position).y⟩ : Pair Rational 1) =
      ⟨(Scans.starts.get (codes.get position)).re, (Scans.starts.get (codes.get position)).im⟩ := by
  rcases (by decide : ∀ entry : Fin 3, entry = 0 ∨ entry = 1 ∨ entry = 2) position with rfl | rfl | rfl
  · have actual := SurfaceReference.Triangle.ray_zero
    change sourceRay 0 = _ at actual
    rewrite [actual]
    rfl
  · have actual := SurfaceReference.Triangle.ray_one
    change sourceRay 1 = _ at actual
    rewrite [actual]
    rfl
  · have actual := SurfaceReference.Triangle.ray_two
    change sourceRay 2 = _ at actual
    rewrite [actual]
    rfl

/-- The original first line sample is at its actual old zero parameter and retained local ray. -/
public theorem old_initial_value (position : Fin 3) :
    Path.value (Scans.linePreparations.get (codes.get position)).edge 1
      (Scans.lineScans.get (codes.get position)).interval.lower =
      (⟨(sourceRay position).x, (sourceRay position).y⟩ : Pair Rational 1) := by
  have parameter := congrArg Interval.Bounds.lower (Scans.line_scan_interval (codes.get position))
  rewrite [parameter, Scans.line_value, Scans.line_position]
  apply (show Scans.linePoint (codes.get position) 0 =
      (⟨(Scans.starts.get (codes.get position)).re,
        (Scans.starts.get (codes.get position)).im⟩ : Pair Rational 1) from ?_).trans (ray_original position).symm
  apply Pair.ext <;> dsimp only [Scans.linePoint] <;> ring1

/-- The same raw corner's actual forward zero endpoint is the original outgoing local ray. -/
private theorem first_value (position : Fin 3) :
    Path.value ((whole (Corners.codes.get position)).edges 3) 1
      ((whole (Corners.codes.get position)).comparisons.get 3).interval.lower =
      (⟨(sourceRay position).x, (sourceRay position).y⟩ : Pair Rational 1) := by
  rewrite [(comparison_interval (Corners.codes.get position) 3).1, Calibration.raw_value]
  have selected : order (Corners.codes.get position) = (true, position) := by
    rcases (by decide : ∀ entry : Fin 3, entry = 0 ∨ entry = 1 ∨ entry = 2) position with rfl | rfl | rfl <;> rfl
  have actual : inputRay (Corners.codes.get position) 0 = sourceRay position := by
    dsimp only [inputRay]
    rewrite [selected]
    apply Point.ext <;> change (1 - 0 : Rational) * _ + 0 * _ = _ <;> ring1
  exact congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1)) actual

/-- The same raw corner's actual forward one endpoint is the next original outgoing ray. -/
private theorem last_value (position : Fin 3) :
    Path.value ((whole (Corners.codes.get position)).edges 3) 1
      ((whole (Corners.codes.get position)).comparisons.get 3).interval.upper =
      (⟨(sourceRay (Corner.nextPosition position)).x,
        (sourceRay (Corner.nextPosition position)).y⟩ : Pair Rational 1) := by
  rewrite [(comparison_interval (Corners.codes.get position) 3).2, Calibration.raw_value]
  have selected : order (Corners.codes.get position) = (true, position) := by
    rcases (by decide : ∀ entry : Fin 3, entry = 0 ∨ entry = 1 ∨ entry = 2) position with rfl | rfl | rfl <;> rfl
  have actual : inputRay (Corners.codes.get position) 1 = sourceRay (Corner.nextPosition position) := by
    dsimp only [inputRay]
    rewrite [selected]
    apply Point.ext <;> change (1 - 1 : Rational) * _ + 1 * _ = _ <;> ring1
  exact congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1)) actual

/-- The complete original initial sample phase agrees with its selected old line sample through actual point values. -/
private theorem first_phase (position : Fin 3) :
    (Scans.lineScans.get (codes.get position)).traversal.initial.direction =
      ((whole (Corners.codes.get position)).comparisons.get 3).traversal.initial.direction :=
  Path.Sample.direction_eq_of_positive_scale
    ((whole (Corners.codes.get position)).comparisons.get 3).traversal.initial
    (Scans.lineScans.get (codes.get position)).traversal.initial 1 (by decide)
    ((old_initial_value position).trans ((first_value position).symm.trans (Pair.scale_one _).symm))

/-- The complete original terminal sample phase agrees with the next old line's genuine initial phase. -/
private theorem last_phase (position : Fin 3) :
    (Scans.lineScans.get (codes.get (Corner.nextPosition position))).traversal.initial.direction =
      ((whole (Corners.codes.get position)).comparisons.get 3).traversal.terminal.direction :=
  Path.Sample.direction_eq_of_positive_scale
    ((whole (Corners.codes.get position)).comparisons.get 3).traversal.terminal
    (Scans.lineScans.get (codes.get (Corner.nextPosition position))).traversal.initial 1 (by decide)
    ((old_initial_value (Corner.nextPosition position)).trans
      ((last_value position).symm.trans (Pair.scale_one _).symm))

/-- Retain the same original shared canonical source and period fold parents. -/
private abbrev canonical := Traces.Sources.Chords.Anchors.canonical

/-- Retain the exact original canonical-period folds, without another quarter or period factory. -/
private abbrev period := Traces.Sources.Chords.Anchors.canonicalFolds

/-- Adopt the complete old initial endpoint observations only after their exact original phase laws. -/
private def first : DependentVector fun position : Fin 3 => Endpoint.Observation canonical period
    ((whole (Corners.codes.get position)).comparisons.get 3).traversal.initial.direction :=
  .ofFn fun position => (Scans.firstAnchors.get (codes.get position)).cast (first_phase position)

/-- Adopt the next retained initial endpoint tuple as the actual terminal endpoint observation. -/
private def last : DependentVector fun position : Fin 3 => Endpoint.Observation canonical period
    ((whole (Corners.codes.get position)).comparisons.get 3).traversal.terminal.direction :=
  .ofFn fun position =>
    (Scans.firstAnchors.get (codes.get (Corner.nextPosition position))).cast (last_phase position)

/-- The complete first endpoint tuple retains its exact phase cast and supplied old owner. -/
private theorem first_original (position : Fin 3) : first.get position =
    (Scans.firstAnchors.get (codes.get position)).cast (first_phase position) :=
  DependentVector.ofFn_get _ position

/-- The complete last endpoint tuple retains its exact phase cast and supplied old owner. -/
private theorem last_original (position : Fin 3) : last.get position =
    (Scans.firstAnchors.get (codes.get (Corner.nextPosition position))).cast (last_phase position) :=
  DependentVector.ofFn_get _ position

/-- The first folded endpoint operand is the same complete original cached fold. -/
private theorem first_fold (position : Fin 3) : (first.get position).fold =
    (Scans.firstAnchors.get (codes.get position)).fold := by
  rewrite [first_original]
  exact Endpoint.Observation.cast_fold _ _

/-- The last folded endpoint operand is the same next original cached fold. -/
private theorem last_fold (position : Fin 3) : (last.get position).fold =
    (Scans.firstAnchors.get (codes.get (Corner.nextPosition position))).fold := by
  rewrite [last_original]
  exact Endpoint.Observation.cast_fold _ _

/-- In particular the diagonal initial tuple is the same old(-1,-1) observation, never the Jacobian(-1,-2) cache. -/
private theorem diagonal_original : HEq (first.get 2) (Scans.firstAnchors.get 3) := by
  rewrite [first_original]
  have original {first last : Direction (1 : Rational)} (same : first = last)
      (actual : Endpoint.Observation canonical period first) : HEq (actual.cast same) actual := by
    cases same
    exact heq_of_eq (Endpoint.Observation.cast_rfl actual)
  exact original (first_phase 2) (Scans.firstAnchors.get 3)

end Coframe.Triangle.Raw.Anchors

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
