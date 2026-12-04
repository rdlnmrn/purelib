module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Physical
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.Triangle
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.North

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Corner
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Relative

import Purelib.Geometry.Plane.Point.RationalMap.Contraction
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
public import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
public import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.Data.Rat.Interval.Basic
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Gram
public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Geometry.Plane.Point.Vector.Matrix
public import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
public import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Surfaces.Triangulation.Face
public import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
public import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Polynomial.Dense.Basic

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

namespace Coframe.Triangle.Angular.CornerSources

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation (Corner)
open Jacobian.Boundary
open Jacobian.Boundary.SurfaceReference.Triangle.Physical

/-- The original three exterior occurrences retain their same alternating six-word positions. -/
@[expose] public def codes : VectorData (Fin 6) 3 := .cons 1 (.cons 3 (.cons 5 .nil))

/-- Each constant corner phase is read from the genuine first Jacobian column at the original retained vertex. -/
@[expose] public def factor (position : Fin 3) : Pair Rational 1 :=
  let point := vertex (Corner.nextPosition position)
  ⟨1 - point.im ^ 2, -(2 * point.im)⟩

/-- The actual original local face fixes all three retained vertex coordinates independently of any phase reading. -/
public theorem vertex_values : vertex 0 = (⟨0, 0⟩ : Canonical) ∧
    vertex 1 = (⟨1, 0⟩ : Canonical) ∧ vertex 2 = (⟨1, 1⟩ : Canonical) := by
  constructor
  · exact SurfaceReference.Triangle.point_zero
  constructor
  · exact SurfaceReference.Triangle.point_one
  · exact SurfaceReference.Triangle.point_two

/-- The actual three corner multipliers retain their nonzero numerical values. -/
private theorem factors : factor 0 = (⟨1, 0⟩ : Pair Rational 1) ∧
    factor 1 = (⟨0, -2⟩ : Pair Rational 1) ∧ factor 2 = (⟨1, 0⟩ : Pair Rational 1) := by
  dsimp only [factor]
  rewrite [show Corner.nextPosition (0 : Fin 3) = 1 by decide,
    show Corner.nextPosition (1 : Fin 3) = 2 by decide,
    show Corner.nextPosition (2 : Fin 3) = 0 by decide,
    vertex_values.1, vertex_values.2.1, vertex_values.2.2]
  decide

/-- The same original three nonzero column phases permit angular cancellation, including the nontrivial middle phase. -/
public theorem factor_nonzero (position : Fin 3) : factor position ≠ 0 := by
  refine Fin.cases ?_ (fun next => Fin.cases ?_ (fun last => Fin.cases ?_
    (fun empty => Fin.elim0 empty) last) next) position
  · rewrite [factors.1]; decide
  · change factor 1 ≠ 0
    rewrite [factors.2.1]; decide
  · change factor 2 ≠ 0
    rewrite [factors.2.2]; decide

/-- The retained coframe reads the original metric entries with its genuine unit denominator. -/
public theorem coframe_matrix (point : Point Rational) :
    Matrix.map (fun table => table.eval (Point.environment point)) Coframe.retained.2 =
      (⟨(1 + point.y ^ 2) ^ 2, 2 * (1 + point.x) * point.y * (1 + point.y ^ 2),
        0, 2 * (1 + point.x) * (1 + point.y ^ 2)⟩ : Matrix Rational) := by
  have clearing : Coframe.retained.1.eval (Point.environment point) = 1 := by
    dsimp only [Coframe.retained]
    rewrite [Matrix.RationalFunctions.squareCoefficients_eq]
    change (Sparse.mul Coframe.first.denominator Coframe.last.denominator).eval (Point.environment point) = 1
    rewrite [Sparse.eval_mul, North.first_denominator, North.last_denominator]
    decide
  have actual := (Coframe.matrix_value point).2
  rewrite [clearing] at actual
  have values := PhysicalSources.Relative.first_value point
  have mixed := PhysicalSources.Relative.mixed_value point
  have density := PhysicalSources.Relative.density_value point
  apply actual.trans
  apply Matrix.ext
  · change (1 : Rational) ^ 2 * sourceMetric.xx.eval (Point.environment point) = _
    rewrite [values]
    ring1
  · change (1 : Rational) ^ 2 * sourceMetric.xy.eval (Point.environment point) = _
    rewrite [mixed]
    ring1
  · change (1 : Rational) ^ 2 * (Purelib.RationalFunctions.Multivariate.RationalFunction.constant 0).eval _ = 0
    rewrite [Purelib.RationalFunctions.Multivariate.RationalFunction.eval_constant]
    ring1
  · change (1 : Rational) ^ 2 * sourceDensity.eval (Point.environment point) = _
    rewrite [density]
    ring1

/-- Each same retained exterior point map reaches its actual fixed original vertex on the whole terminal side. -/
public theorem corner_point (position : Fin 3) (time : Rational) :
    (SurfaceReference.Triangle.corners.get position).points.eval (⟨1, time⟩ : Point Rational) =
      (⟨(vertex (Corner.nextPosition position)).re,
        (vertex (Corner.nextPosition position)).im⟩ : Point Rational) := by
  rewrite [(SurfaceReference.Triangle.corners.get position).points_original]
  have read := RationalMap.Contraction.eval (⟨0, 0⟩ : Canonical)
    (vertex (Corner.nextPosition position)) (vertex (Corner.nextPosition position)) (⟨1, time⟩ : Canonical)
  apply read.trans
  rewrite [RationalMap.Contraction.point_same, Affine.line_one]
  rfl

/-- The original exterior clearing remains exactly one, using its same four genuine Jacobian denominator caches. -/
private theorem corner_denominator (position : Fin 3) (time : Rational) :
    (SurfaceReference.Triangle.corners.get position).source.denominator.eval
      (Point.environment (⟨1, time⟩ : Point Rational)) = 1 := by
  have actual := (SurfaceReference.Triangle.corners.get position).denominator_value (⟨1, time⟩ : Canonical)
  have entries := Jacobian.Corner.entry_denominators
    ((SurfaceReference.Triangle.corners.get position).points.eval (⟨1, time⟩ : Point Rational))
  dsimp only at actual
  rewrite [entries.1, entries.2.1, entries.2.2.1, entries.2.2.2] at actual
  exact actual.trans (by decide)

/-- Each original physical corner coordinate pair reads its genuine Jacobian action at the same fixed vertex. -/
public theorem original_image (position : Fin 3) (time : Rational) :
    Grid.image ((SurfaceReference.Triangle.corners.get position).coordinates 0)
      ((SurfaceReference.Triangle.corners.get position).coordinates 1) ⟨1, time⟩ =
    Point.Vector.transform
      (Matrix.RationalFunctions.eval
        (Point.environment (⟨(vertex (Corner.nextPosition position)).re,
          (vertex (Corner.nextPosition position)).im⟩ : Point Rational)) slopeExpressions.jacobian)
      (inputRay (codes.get position) time) := by
  let actual := SurfaceReference.Triangle.corners.get position
  have domain : actual.points.Defined (⟨1, time⟩ : Point Rational) := by
    rewrite [actual.points_original]
    exact RationalMap.Contraction.defined _ _ _ _
  have rays : actual.vectors.Defined (⟨1, time⟩ : Point Rational) := by
    rewrite [actual.vectors_original]
    exact RationalMap.Contraction.rays_defined _ _ _
  have defined := slope_defined (⟨(actual.points.eval (⟨1, time⟩ : Point Rational)).x,
    (actual.points.eval (⟨1, time⟩ : Point Rational)).y⟩ : Canonical)
  have image := Grid.Jacobian.along_image_value slopeExpressions actual.points actual.vectors actual.result
    actual.result_original actual.source actual.coordinates actual.coordinates_original
    (⟨1, time⟩ : Canonical) domain rays defined
  rewrite [corner_denominator, corner_point, actual.vectors_original, RationalMap.Contraction.rays_eval] at image
  have ray : (⟨(1 - time) * (sourceRay position).x + time * (sourceRay (Corner.nextPosition position)).x,
      (1 - time) * (sourceRay position).y + time * (sourceRay (Corner.nextPosition position)).y⟩ :
      Point Rational) = inputRay (codes.get position) time := by
    refine Fin.cases rfl (fun next => Fin.cases rfl (fun last => Fin.cases rfl
      (fun empty => Fin.elim0 empty) last) next) position
  change Grid.image (actual.coordinates 0) (actual.coordinates 1) ⟨1, time⟩ =
    Point.Vector.scale ((1 : Rational) ^ 2)
      (Point.Vector.transform _
        (⟨(1 - time) * (sourceRay position).x + time * (sourceRay (Corner.nextPosition position)).x,
          (1 - time) * (sourceRay position).y + time * (sourceRay (Corner.nextPosition position)).y⟩ :
          Point Rational)) at image
  rewrite [ray] at image
  exact image.trans (by apply Point.ext <;> dsimp only [Point.Vector.scale] <;> ring1)

/-- The genuine three coframe terminal edges are constant-phase images of the same original physical corner edges. -/
public theorem values (position : Fin 3) (time : Rational) :
    Path.value ((whole (codes.get position)).edges 1) 1 time =
      factor position * Path.value ((SurfaceReference.Triangle.whole.get (codes.get position)).edges 1) 1 time := by
  have target := (whole (codes.get position)).value 1 time
  have source := (SurfaceReference.Triangle.whole.get (codes.get position)).value 1 time
  have right : Affine.line (Grid.WholeSides.start Box.unit 1)
      (Grid.WholeSides.finish Box.unit 1 - Grid.WholeSides.start Box.unit 1) time = (⟨1, time⟩ : Canonical) := by
    have bounds := Grid.WholeSides.unit_parameters
    rewrite [bounds.2.2.1, bounds.2.2.2.1]
    apply Canonical.ext
    · change 1 + (time * (1 - 1) - 0 * (1 - 0)) = 1
      ring1
    · change 0 + (time * (1 - 0) + 0 * (1 - 1)) = time
      ring1
  rewrite [right] at target source
  have coframe := field_value (codes.get position) (⟨1, time⟩ : Canonical)
  rewrite [Matrix.identityInterpolation_one] at coframe
  have point : (pointMaps (codes.get position)).eval (⟨1, time⟩ : Point Rational) =
      (⟨(vertex (Corner.nextPosition position)).re,
        (vertex (Corner.nextPosition position)).im⟩ : Point Rational) := by
    refine Fin.cases ?_ (fun next => Fin.cases ?_ (fun last => Fin.cases ?_
      (fun empty => Fin.elim0 empty) last) next) position
    all_goals exact corner_point _ time
  rewrite [point, coframe_matrix] at coframe
  have original := original_image position time
  rewrite [Jacobian.jacobian_value] at original
  have sourceValue : Path.value ((SurfaceReference.Triangle.whole.get (codes.get position)).edges 1) 1 time =
      (⟨(Point.Vector.transform
        (⟨1 - (vertex (Corner.nextPosition position)).im ^ 2,
          -(2 * (1 + (vertex (Corner.nextPosition position)).re) * (vertex (Corner.nextPosition position)).im),
          2 * (vertex (Corner.nextPosition position)).im,
          2 * (1 + (vertex (Corner.nextPosition position)).re)⟩ : Matrix Rational)
        (inputRay (codes.get position) time)).x,
        (Point.Vector.transform
        (⟨1 - (vertex (Corner.nextPosition position)).im ^ 2,
          -(2 * (1 + (vertex (Corner.nextPosition position)).re) * (vertex (Corner.nextPosition position)).im),
          2 * (vertex (Corner.nextPosition position)).im,
          2 * (1 + (vertex (Corner.nextPosition position)).re)⟩ : Matrix Rational)
        (inputRay (codes.get position) time)).y⟩ : Pair Rational 1) := by
    rcases (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) position with
      rfl | rfl | rfl
    all_goals exact source.trans (congrArg (fun point : Point Rational =>
      (⟨point.x, point.y⟩ : Pair Rational 1)) original)
  rewrite [sourceValue]
  exact target.trans ((congrArg (fun point : Point Rational =>
    (⟨point.x, point.y⟩ : Pair Rational 1)) coframe).trans (by
    apply Pair.ext
    all_goals dsimp only [Point.Vector.transform, factor]
    all_goals simp only [Pair.mul_re, Pair.mul_im]
    all_goals ring1))

/-- Genuine whole-value and finite polynomial-jet transport identify the two same retained corner coefficients. -/
private theorem coefficient (position : Fin 3) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.turning ((whole (codes.get position)).edges 1)
        ((whole (codes.get position)).edges 1).derivatives 1 time =
      Path.turning ((SurfaceReference.Triangle.whole.get (codes.get position)).edges 1)
        ((SurfaceReference.Triangle.whole.get (codes.get position)).edges 1).derivatives 1 time := by
  let target := whole (codes.get position)
  let source := SurfaceReference.Triangle.whole.get (codes.get position)
  have sourceNonzero : Path.value (source.edges 1) 1 time ≠ 0 :=
    Path.value_ne_zero (source.comparisons.get 1).traversal.cover 1
      ⟨(source.comparisons.get 1).start_eq.trans_le ((source.unit 1).1.trans_le lower),
        upper.trans_eq ((source.unit 1).2.symm.trans (source.comparisons.get 1).stop_eq.symm)⟩
  have targetNonzero : Path.value (target.edges 1) 1 time ≠ 0 :=
    Path.value_ne_zero (target.comparisons.get 1).traversal.cover 1
      ⟨(target.comparisons.get 1).start_eq.trans_le ((target.unit 1).1.trans_le lower),
        upper.trans_eq ((target.unit 1).2.symm.trans (target.comparisons.get 1).stop_eq.symm)⟩
  exact Path.turning_constant_multiple_of_values (source.edges 1) (target.edges 1)
    (source.edges 1).derivatives (target.edges 1).derivatives rfl rfl 1 (by decide)
    (factor position) (factor_nonzero position) 0 1 (by decide)
    (fun amount _ _ => values position amount) time sourceNonzero targetNonzero

/-- Adopt each same original physical corner programme at its original six-word index. -/
public abbrev program (position : Fin 3) :=
  Perimeter.programs.get (codes.get position)

/-- The same complete physical corner observation retains its original chronological comparison controller. -/
public abbrev observation (position : Fin 3) : (program position).Observation :=
  Perimeter.observations.get (codes.get position)

/-- Actual constant-phase jet identities admit the original physical programme to its retained coframe corner edge. -/
public theorem admitted (position : Fin 3) : (program position).Admits
    (fun time => (⟨Path.turning ((whole (codes.get position)).edges 1)
      ((whole (codes.get position)).edges 1).derivatives 1 time, 0⟩ : Canonical)) := by
  apply (Perimeter.admitted (codes.get position)).congr
  intro time lower upper
  exact congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical))
    (coefficient position time lower upper).symm

/-- The programme selector returns the exact original physical source value, without a constructor call. -/
private theorem program_original (position : Fin 3) : program position =
    Perimeter.programs.get (codes.get position) := by rfl

/-- The full supplied physical observation is retained, including all actual head, geometric and request fields. -/
private theorem observation_original (position : Fin 3) : HEq (observation position)
    (Perimeter.observations.get (codes.get position)) := by rfl

/-- Every admitted coframe corner keeps the identical original physical output-to-geometric comparison pointer. -/
private theorem comparison_original (position : Fin 3) : HEq (observation position).comparison
    (Perimeter.observations.get (codes.get position)).comparison := by rfl

/-- Read the complete adopted observation and its same retained controller as a direct cache view. -/
private def retained (position : Fin 3) := (observation position, (observation position).comparison)

/-- Complete retained values are the actual original physical corner entries at their original alternating indices. -/
private theorem retained_original (position : Fin 3) : retained position =
    (Perimeter.observations.get (codes.get position),
      (Perimeter.observations.get (codes.get position)).comparison) := by rfl

end Coframe.Triangle.Angular.CornerSources

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
