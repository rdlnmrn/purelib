module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.North.Mesh

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference

public import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Surfaces.Triangulation.Face.Coframe
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Algebra.Quadratic.Pair.Scale
public import Purelib.Data.Rat.Interval.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
public import Purelib.Geometry.Plane.Metric.Euclidean
public import Purelib.Geometry.Plane.Metric.Gram
public import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
public import Purelib.Geometry.Rational.Affine
public import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Geometry.Triangles.Metric.Lifted
public import Purelib.Geometry.Triangles.Metric
import Purelib.Geometry.Triangles.Metric.Direction
public import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
public import Purelib.Algebra.Quadratic.Pair.Basic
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

namespace Coframe.Triangle.Calibration

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Triangles.Metric (Dissection)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Jacobian.Boundary

/-- Retain the same original three local source points as the Euclidean reference's actual indices. -/
public abbrev points := (SurfaceReference.reference.inputs 1).points

/-- Construct only the genuinely distinct local Euclidean dissection on those same retained original points.

The original positive oriented area supplies its geometric partition.
The original local Face and its varying coframe remain separate operands;
no global replacement realization or metric matching is introduced.
-/
@[expose] public def euclideanTriangle : Dissection Gram.euclidean (points 0) (points 1) (points 2) :=
  Dissection.ofVertices Gram.euclidean Gram.euclidean_positive (points 0) (points 1) (points 2) original.oriented

/-- The local reference has its exact original dissection constructor and point owners. -/
private theorem euclideanTriangle_original : euclideanTriangle =
    Dissection.ofVertices Gram.euclidean Gram.euclidean_positive (points 0) (points 1) (points 2)
      original.oriented := by rfl

/-- The reference dissection's outgoing rays are exactly the original local Face's actual outgoing rays. -/
private theorem edge_original (position : Fin 3) : euclideanTriangle.edgeVectorAt position = sourceRay position := by
  rcases (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) position with rfl | rfl | rfl
  · exact euclideanTriangle.first.left_eq.trans (original.edgeVector_readback 0).symm
  · exact euclideanTriangle.second.left_eq.trans (original.edgeVector_readback 1).symm
  · exact euclideanTriangle.third.left_eq.trans (original.edgeVector_readback 2).symm

/-- The distinct Euclidean corner caches retain the same actual incoming local Face rays. -/
private theorem right_original (position : Fin 3) :
    euclideanTriangle.rightVectorAt position = original.triangle.rightVectorAt position := by
  rcases (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) position with rfl | rfl | rfl
  · exact euclideanTriangle.first.right_eq.trans (original.rightVector_readback 0).symm
  · exact euclideanTriangle.second.right_eq.trans (original.rightVector_readback 1).symm
  · exact euclideanTriangle.third.right_eq.trans (original.rightVector_readback 2).symm

/-- A single retained unit-factor parameter map supplies the actual Euclidean identity-frame index. -/
@[expose] public def referenceMap : Pair.ParameterMap Rational Gram.euclidean.determinant 1 :=
  Pair.ParameterMap.ofFactor 1 (by decide) (by decide)

/-- The separate reference parameter map retains its exact unit-factor constructor. -/
public theorem referenceMap_original : referenceMap =
    Pair.ParameterMap.ofFactor 1 (by decide) (by decide) := by rfl

/-- The genuine constant Euclidean reference frame is constructed once, independently of the varying physical metric. -/
@[expose] public def referenceFrame : Gram.Frame Gram.euclidean referenceMap (⟨1, 0⟩ : Point Rational) :=
  Gram.Frame.ofQuadrance referenceMap (by decide) ⟨1, 0⟩ 1 (by decide) (by decide)

/-- The identity frame retains its actual reference-map, axis and cached quadrance constructor. -/
private theorem referenceFrame_original : referenceFrame =
    Gram.Frame.ofQuadrance referenceMap (by decide) ⟨1, 0⟩ 1 (by decide) (by decide) := by rfl

/-- The separate local reference frame has its true identity matrix. -/
public theorem reference_matrix : referenceFrame.map.matrix = Matrix.identity := by
  rewrite [referenceFrame.first_axis_matrix]
  apply Matrix.ext <;> decide

/-- The original raw3 side is forward in its own ray parameter, distinct from the reversed boundary occurrence. -/
public theorem raw_parameter (time : Rational) :
    Affine.line (Grid.WholeSides.start Box.unit 3)
      (Grid.WholeSides.finish Box.unit 3 - Grid.WholeSides.start Box.unit 3) time = ⟨0, time⟩ := by
  have actual := Grid.WholeSides.unit_parameters
  rewrite [actual.2.2.2.2.2.2.1, actual.2.2.2.2.2.2.2]
  apply Canonical.ext
  · change (0 : Rational) + (time * (0 - 0) - 0 * (1 - 0)) = 0
    ring1
  · change (0 : Rational) + (time * (1 - 0) + 0 * (0 - 0)) = time
    ring1

/-- Each same retained raw polynomial reads the original ray field because its interpolation coordinate is zero. -/
public theorem raw_value (index : Fin 6) (time : Rational) :
    Path.value ((whole index).edges 3) (1 : Rational) time =
      (⟨(inputRay index time).x, (inputRay index time).y⟩ : Pair Rational 1) :=
  original.coframe_raw_value matrices rays coordinates realized rays_original whole index 1 time

/-- The separate Euclidean dissection supplies its own retained local corner turn. -/
private def corner (position : Fin 3) : Lifted 1 :=
  Lifted.positiveTurn Gram.euclidean_positive.2 (euclideanTriangle.directionAt position)

/-- The six retained forward raw scans have their independently calibrated local Euclidean full turn.

The true side rays, exterior sectors and original cyclic incidence derive
this lift from the same independent comparisons. It is not a physical
Trace, source-programme, canonical-period or global Euler identification.
-/
public theorem raw_turn :
    Lifted.sum (by decide : (0 : Rational) < 1)
      (fun index => ((whole index).comparisons.get 3).traversal.turn) JacobianTriangle.word =
        Lifted.fullTurn (by decide : (0 : Rational) < 1) := by
  let side : Fin 3 → Fin 6 := fun position => Fin.cases 0 (fun rest => Fin.cases 2 (fun _ => 4) rest) position
  let exterior : Fin 3 → Fin 6 := fun position => Fin.cases 5 (fun rest => Fin.cases 1 (fun _ => 3) rest) position
  have sideValues (position : Fin 3) (time : Rational) :
      Path.value ((whole (side position)).edges 3) (1 : Rational) time =
        let vector := Point.Vector.transform referenceFrame.map.matrix (euclideanTriangle.edgeVectorAt position)
        Pair.scale 1 ⟨vector.x, vector.y⟩ := by
    have ray : inputRay (side position) time = sourceRay position := by
      rcases (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) position with
        rfl | rfl | rfl <;> rfl
    dsimp only
    rewrite [reference_matrix, Point.Vector.transform_identity, edge_original]
    exact (raw_value (side position) time).trans ((congrArg
      (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1)) ray).trans
        (Pair.scale_one _).symm)
  have exteriorValues (position : Fin 3) (time : Rational) :
      Path.value ((whole (exterior position)).edges 3) (1 : Rational) time =
        let first := Point.Vector.transform referenceFrame.map.matrix
          (Point.Vector.opposite (euclideanTriangle.rightVectorAt position))
        let last := Point.Vector.transform referenceFrame.map.matrix (euclideanTriangle.edgeVectorAt position)
        Pair.scale 1 ⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩ := by
    let previous := Corner.previousPosition position
    have incoming : Point.Vector.opposite (euclideanTriangle.rightVectorAt position) = sourceRay previous := by
      have actual := original.next_rightVector previous
      rewrite [Corner.next_previous_position] at actual
      exact (congrArg Point.Vector.opposite ((right_original position).trans actual)).trans
        (Point.Vector.opposite_opposite (sourceRay previous))
    have ray : inputRay (exterior position) time =
        (⟨(1 - time) * (sourceRay previous).x + time * (sourceRay position).x,
          (1 - time) * (sourceRay previous).y + time * (sourceRay position).y⟩ : Point Rational) := by
      rcases (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) position with
        rfl | rfl | rfl <;> rfl
    dsimp only
    rewrite [reference_matrix, Point.Vector.transform_identity, Point.Vector.transform_identity,
      incoming, edge_original]
    have actual := (raw_value (exterior position) time).trans
      (congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1)) ray)
    exact actual.trans (by apply Pair.ext <;> dsimp only [Pair.scale] <;> ring1)
  have actual := euclideanTriangle.reference_scan_sum referenceFrame (by decide)
    corner (fun _ => rfl) (fun index => (whole index).comparisons.get 3) side exterior
    (fun index => (whole index).unit 3) (fun _ => 1) (fun _ => 1)
    (fun _ => by decide) (fun _ => by decide) sideValues exteriorValues
  exact actual

end Coframe.Triangle.Calibration

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Coframe.Triangle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Algebra.Quadratic (Pair)

/-- Each same retained whole comparison has its actual original unit interval endpoints. -/
public theorem comparison_interval (index : Fin 6) (boundary : Fin 4) :
    ((whole index).comparisons.get boundary).interval.lower = 0 ∧
      ((whole index).comparisons.get boundary).interval.upper = 1 :=
  ⟨((whole index).comparisons.get boundary).start_eq.trans ((whole index).unit boundary).1,
    ((whole index).comparisons.get boundary).stop_eq.trans ((whole index).unit boundary).2⟩

/-- The same six terminal coframe scans have their full turn from actual fillings and independent Euclidean calibration.

The original ordered comparisons and endpoint samples remain unchanged.
This reads the coframe boundary only: varying physical Trace, connection,
programme, period and Euler correspondences are separate claims.
-/
public theorem terminal_turn :
    Lifted.sum (by decide : (0 : Rational) < 1)
      (fun index => ((whole index).comparisons.get 1).traversal.turn) JacobianTriangle.word =
        Lifted.fullTurn (by decide : (0 : Rational) < 1) :=
  original.coframe_turn (⟨0, 0⟩ : Canonical) pointMaps (fun selected => pointMaps_original selected)
    Coframe.retained.2 matrices rays coordinates realized
    (fun selected parameters => (matrix_value selected parameters).2.trans
      (Coframe.matrix_value ((pointMaps selected).eval
        (⟨parameters.re, parameters.im⟩ : Point Rational))).2.symm)
    rays_original horizontal vertical floor (fun index => (entries.get index).1.val)
    North.Mesh.proper (fun index => (entries.get index).1.property)
    (fun index => (entries.get index).2) whole (fun _ => rfl)
    Calibration.euclideanTriangle Calibration.referenceFrame (by decide) Calibration.reference_matrix

end Coframe.Triangle

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
