module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.CurvesBoundary

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.Triangle
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Calibration

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
import Purelib.RationalFunctions.Curve.Differential

import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
public import Purelib.Data.Rat.Interval.Basic
public import Purelib.Topology.Chain.PathBoundary
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding
import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Plane.Point.RationalMap.Composition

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

namespace Jacobian.Boundary.SurfaceReference.Triangle.Curves.Perimeter.Word

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data renaming Vector → VectorData
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

/-- Each actual side occurrence retains its positive-cleared nonlinear chart velocity.

The original bounded order selects the retained side position. Odd corner
occurrences keep their independent affine scans; these are not identified
with manifold velocities.
-/
public theorem side_value (index : Fin 6) (isSide : (JacobianTriangle.order index).1 = false)
    (time : Rational) :
    let position := (JacobianTriangle.order index).2
    Pair.scale ((sides.get position).source.denominator.eval
      (Point.environment
        (⟨1, time⟩ : Point Rational)) ^ 2)
      (⟨((differentials.get position).tangent time).re,
        ((differentials.get position).tangent time).im⟩ : Pair Rational 1) =
      Path.value ((whole.get index).edges 1) 1 time := by
  revert isSide
  refine Fin.cases ?_ (fun next => Fin.cases ?_ (fun next => Fin.cases ?_
    (fun next => Fin.cases ?_ (fun next => Fin.cases ?_
      (fun next => Fin.cases ?_ (fun empty => Fin.elim0 empty) next) next) next) next) next) index
  · intro _
    exact scan_value 0 time
  · intro impossible
    exact Bool.noConfusion impossible
  · intro _
    exact scan_value 1 time
  · intro impossible
    exact Bool.noConfusion impossible
  · intro _
    exact scan_value 2 time
  · intro impossible
    exact Bool.noConfusion impossible

/-- The exact original grid vertices identify terminal-side endpoints with the two retained connector endpoints. -/
private theorem connector_endpoints {horizontal vertical : Sparse Rational 2}
    (actual : Grid.WholeSides horizontal vertical Box.unit) :
    Path.value (actual.edges 0) 1 1 = Path.value (actual.edges 1) 1 0 ∧
      Path.value (actual.edges 2) 1 0 = Path.value (actual.edges 1) 1 1 := by
  have parameters := Grid.WholeSides.unit_parameters
  constructor
  · rewrite [actual.value 0 1, actual.value 1 0, Affine.line_one, Affine.line_zero,
      parameters.2.1, parameters.2.2.1]
    rfl
  · rewrite [actual.value 2 0, actual.value 1 1, Affine.line_zero, Affine.line_one,
      parameters.2.2.2.2.1, parameters.2.2.2.1]
    rfl

/-- Genuine reflected connectors give actual terminal endpoints and their positive clearing ratio. -/
private theorem endpoint_values (index : Fin 6) :
    0 < JacobianTriangle.ratio 1 slopeExpressions (⟨0, 0⟩ : Canonical) sides corners index 1 ∧
    Path.value ((whole.get (JacobianTriangle.successor index)).edges 1) 1 0 =
      Pair.scale
        (JacobianTriangle.ratio 1 slopeExpressions (⟨0, 0⟩ : Canonical) sides corners index 1)
        (Path.value ((whole.get index).edges 1) 1 1) := by
  have original := JacobianTriangle.reflected 1 slopeExpressions (⟨0, 0⟩ : Canonical) sides corners
    4 Jacobian.ceiling whole Box.unit (by decide) vertices_inside Jacobian.bounds
    1 index 1 ⟨by decide, by decide⟩
  have reflected := original.2
  rewrite [show (1 : Rational) - 1 = 0 by decide] at reflected
  exact ⟨original.1, (connector_endpoints (whole.get (JacobianTriangle.successor index))).1.symm.trans
    (reflected.trans (congrArg (Pair.scale _) (connector_endpoints (whole.get index)).2))⟩

/-- Both original normalized endpoint samples meet from the actual whole geometry, with no replaced direction cache. -/
public theorem directions_meet (index : Fin 6) :
    ((compared.get index).get 1).traversal.terminal.direction =
      ((compared.get (JacobianTriangle.successor index)).get 1).traversal.initial.direction := by
  rewrite [retained_comparisons index, retained_comparisons (JacobianTriangle.successor index)]
  let first := (whole.get index).comparisons.get 1
  let last := (whole.get (JacobianTriangle.successor index)).comparisons.get 1
  have firstTime : first.interval.upper = 1 := first.stop_eq.trans ((whole.get index).unit 1).2
  have lastTime : last.interval.lower = 0 :=
    last.start_eq.trans ((whole.get (JacobianTriangle.successor index)).unit 1).1
  have actual := endpoint_values index
  have scaled : Path.value ((whole.get (JacobianTriangle.successor index)).edges 1) 1 last.interval.lower =
      Pair.scale
        (JacobianTriangle.ratio 1 slopeExpressions (⟨0, 0⟩ : Canonical) sides corners index 1)
        (Path.value ((whole.get index).edges 1) 1 first.interval.upper) :=
    (congrArg (Path.value ((whole.get (JacobianTriangle.successor index)).edges 1) (1 : Rational)) lastTime).trans
      (actual.2.trans (congrArg (Pair.scale _) (congrArg
        (Path.value ((whole.get index).edges 1) (1 : Rational)) firstTime).symm))
  exact (Path.Sample.direction_eq_of_positive_scale first.traversal.terminal last.traversal.initial _
    actual.1 scaled).symm

/-- The exact original six-direction word is an ordered endpoint path with both original endpoints retained. -/
private theorem ordered_path : PathEndpoints
    (fun index : Fin 6 => ((compared.get index).get 1).traversal.initial.direction)
    (fun index : Fin 6 => ((compared.get index).get 1).traversal.terminal.direction)
    JacobianTriangle.word ((compared.get 0).get 1).traversal.initial.direction
    ((compared.get 5).get 1).traversal.terminal.direction := by
  let first := fun index : Fin 6 => ((compared.get index).get 1).traversal.initial.direction
  let last := fun index : Fin 6 => ((compared.get index).get 1).traversal.terminal.direction
  have next : ∀ index : Fin 5, JacobianTriangle.successor index.castSucc = index.succ := by decide
  have adjacent (index : Fin 5) : last index.castSucc = first index.succ :=
    (directions_meet index.castSucc).trans (congrArg first (next index))
  have actual := Purelib.Topology.Chain.PathBoundary.pathEndpoints_ofFn first last
    (fun index : Fin 6 => index) adjacent
  have word : List.ofFn (fun index : Fin 6 => index) = JacobianTriangle.word := by decide
  rewrite [word] at actual
  exact actual

/-- The actual last corner meets the original initial physical ray through its genuine cyclic connector. -/
public theorem closed_directions : ((compared.get 5).get 1).traversal.terminal.direction =
    ((compared.get 0).get 1).traversal.initial.direction := directions_meet 5

/-- The exact original tangent/corner occurrence word is closed without a closure or turn hypothesis. -/
public theorem closed_path : PathEndpoints
    (fun index : Fin 6 => ((compared.get index).get 1).traversal.initial.direction)
    (fun index : Fin 6 => ((compared.get index).get 1).traversal.terminal.direction)
    JacobianTriangle.word ((compared.get 0).get 1).traversal.initial.direction
    ((compared.get 0).get 1).traversal.initial.direction :=
  ordered_path.castFinish closed_directions

/-- The actual endpoint telescope reads signed crossings from the proved filling/reference calibration. -/
private theorem crossings_euler :
    (JacobianTriangle.word.map (fun index => ((compared.get index).get 1).traversal.crossings)).foldl Int.add 0 =
      Quadrilateral.disk.eulerCharacteristic := by
  have original := Comparison.sum_initial_compose_turn
    (fun index : Fin 6 => (compared.get index).get 1) common.positive JacobianTriangle.word closed_path
  have integer := Lifted.compose_left_cancel _ _ _ original
  have retained := Calibration.physical_euler_turn.symm.trans integer
  exact (congrArg Lifted.winding retained).symm

/-- The same original count has value one from the independently counted original disk Euler data. -/
private theorem crossings_one :
    (JacobianTriangle.word.map (fun index => ((compared.get index).get 1).traversal.crossings)).foldl Int.add 0 = 1 :=
  crossings_euler.trans Quadrilateral.euler

/-- The original raw index telescope keeps both actual endpoint quarter phases before cyclic cancellation. -/
public theorem raw_endpoints :
    (JacobianTriangle.word.map (fun index => ((whole.get index).edges 1).doubledWinding)).foldl Int.add 0 =
      Winding.quarterPhase ((whole.get 5).edges 1) ((compared.get 5).get 1).interval.upper -
        Winding.quarterPhase ((whole.get 0).edges 1) ((compared.get 0).get 1).interval.lower +
      4 * (JacobianTriangle.word.map
        (fun index => ((compared.get index).get 1).traversal.crossings)).foldl Int.add 0 := by
  have original := Comparison.sum_raw_of_path (fun index : Fin 6 => (compared.get index).get 1)
    JacobianTriangle.word ordered_path
  have first := ((compared.get 0).get 1).traversal.initial.quarterPhase_readback
  have last := ((compared.get 5).get 1).traversal.terminal.quarterPhase_readback
  rewrite [← first, ← last] at original
  exact original

/-- The genuine cyclic endpoint correspondence cancels exactly the two original included-cut phase operands. -/
private theorem endpoint_phase :
    Winding.quarterPhase ((whole.get 5).edges 1) ((compared.get 5).get 1).interval.upper =
      Winding.quarterPhase ((whole.get 0).edges 1) ((compared.get 0).get 1).interval.lower :=
  ((compared.get 5).get 1).traversal.terminal.quarterPhase_eq_of_direction_eq
    ((compared.get 0).get 1).traversal.initial closed_directions

/-- The same independently scanned six physical occurrences retain the repository's factor-four raw normalization. -/
private theorem raw_four :
    (JacobianTriangle.word.map (fun index => ((whole.get index).edges 1).doubledWinding)).foldl Int.add 0 = 4 := by
  have original := Comparison.closed_sum_raw (fun index : Fin 6 => (compared.get index).get 1)
    JacobianTriangle.word closed_path
  exact original.trans ((congrArg (fun count : Int => 4 * count) crossings_one).trans (by decide))

end Jacobian.Boundary.SurfaceReference.Triangle.Curves.Perimeter.Word

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
