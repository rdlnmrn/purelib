module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.NativeFrame
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Source
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Endpoints

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Core
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference

import Purelib.Geometry.Plane.Metric.Frame
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Holonomy
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Angular
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
public import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Gram
public import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Topology.Surface.Triangulation.Edge
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Geometry.Triangles.Metric
import Purelib.Geometry.Triangles.Metric.Direction
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic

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
namespace Jacobian.Boundary.SurfaceReference.NativeFrame.Crossings

open Purelib.Geometry.Surfaces.Triangulation.Turning
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- Build only the genuinely missing original internal-edge seam and its inverse cache once. -/
@[expose] public def bank : Seam.Bank common := Seam.Bank.ofCommon common

/-- Both original seam axes are the same physical mesh edge with its genuine opposite orientation. -/
private theorem axes (cell : Fin Quadrilateral.disk.internalEdges.length) :
    (reference.realization.face
      (Quadrilateral.surface.incidence.corner (.interior cell false)).face).triangle.edgeVectorAt
        (Quadrilateral.surface.incidence.corner (.interior cell false)).position =
      Point.Vector.opposite ((reference.realization.face
        (Quadrilateral.surface.incidence.corner (.interior cell true)).face).triangle.edgeVectorAt
          (Quadrilateral.surface.incidence.corner (.interior cell true)).position) := by
  have first := reference.edgeVector_eq (Quadrilateral.surface.incidence.corner (.interior cell false))
  have last := reference.edgeVector_eq (Quadrilateral.surface.incidence.corner (.interior cell true))
  apply first.trans
  apply Eq.trans ?_ (congrArg Point.Vector.opposite last).symm
  refine Fin.cases ?_ (fun index => Fin.elim0 index) cell
  decide

/-- Every true face adopts the same retained positive parameter factor two. -/
private theorem factor_value (face : Fin 2) : (common.maps.get face).factor = change.factor :=
  CommonParameter.ofFrame_factor (realization := reference.realization)
    form face_form (by decide : (0 : Rational) < 1) change (by decide) frame face

/-- The original common-metric seam map is identity because its retained source and target frames genuinely match.

This concerns the original coordinate transition, whose source and target
reference-ray phases remain distinct and are retained separately.
-/
private theorem map_identity (cell : Fin Quadrilateral.disk.internalEdges.length) :
    (bank.seams.get cell).transition.map = Matrix2.Invertible.identity (by decide) := by
  let seam := bank.seams.get cell
  have forms := (face_form (Quadrilateral.surface.incidence.corner (.interior cell true)).face).trans
    (face_form (Quadrilateral.surface.incidence.corner (.interior cell false)).face).symm
  have factors := (factor_value (Quadrilateral.surface.incidence.corner (.interior cell true)).face).trans
    (factor_value (Quadrilateral.surface.incidence.corner (.interior cell false)).face).symm
  have matching := Gram.Frame.map_congr seam.source seam.target forms factors (axes cell).symm
  exact seam.transition.map_eq_identity matching.symm

/-- Both oriented original seam lookups retain the genuine identity matrix and inverse evidence. -/
public theorem selected_identity (cell : Fin Quadrilateral.disk.internalEdges.length) (reversed : Bool) :
    bank.map cell reversed = Matrix2.Invertible.identity (by decide) := by
  cases reversed with
  | false => exact map_identity cell
  | true =>
    have retained := bank.map_reverse cell false
    change bank.map cell true = (bank.map cell false).inverse at retained
    exact retained.trans ((congrArg Matrix2.Invertible.inverse (map_identity cell)).trans
      (Matrix2.Invertible.inverse_identity (by decide)))

/-- The two actual face-reference phases remain nontrivial despite the matched coordinate map. -/
private theorem phase_value (cell : Fin Quadrilateral.disk.internalEdges.length) (reversed : Bool) :
    (bank.phase cell reversed).value =
      if reversed then Direction.normalizedPair (⟨1, -2⟩ : Pair Rational 1)
      else Direction.normalizedPair (⟨1, 2⟩ : Pair Rational 1) := by
  let first := Seam.referenceCorner (owner := Quadrilateral.disk)
    (Seam.sourceCorner (surface := Quadrilateral.surface) cell reversed).face
  let last := Seam.referenceCorner (owner := Quadrilateral.disk)
    (Seam.targetCorner (surface := Quadrilateral.surface) cell reversed).face
  let axis := (reference.realization.face first.face).triangle.edgeVectorAt first.position
  have nonzero := (reference.realization.face first.face).triangle.edgeVectorAt_nonzero first.position
  have actual := common.ray_frame_value last (frames.get last.face)
    (Point.Vector.transform (bank.map cell reversed).matrix axis)
    (Point.Vector.transform_nonzero (bank.map cell reversed) axis nonzero)
  have matrix := congrArg Matrix2.Invertible.matrix (selected_identity cell reversed)
  change (bank.map cell reversed).matrix = Matrix2.identity at matrix
  have sourceAxis := reference.edgeVector_eq first
  have targetAxis := reference.edgeVector_eq last
  change axis = _ at sourceAxis
  apply actual.trans
  rewrite [frame_matrix, matrix, Point.Vector.transform_identity, sourceAxis, targetAxis, base_matrix_value]
  dsimp only [first, last]
  refine Fin.cases ?_ (fun index => Fin.elim0 index) cell
  cases reversed <;> decide

/-- The actual retained seam phase acts on every original nonzero chart vector in its true source and target faces. -/
private theorem ray_action (cell : Fin Quadrilateral.disk.internalEdges.length) (reversed : Bool)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    common.ray (Seam.referenceCorner (owner := Quadrilateral.disk)
      (Seam.targetCorner (surface := Quadrilateral.surface) cell reversed).face) vector nonzero =
      Direction.multiply common.positive (bank.phase cell reversed)
        (common.ray (Seam.referenceCorner (owner := Quadrilateral.disk)
          (Seam.sourceCorner (surface := Quadrilateral.surface) cell reversed).face) vector nonzero) := by
  have matrix := congrArg Matrix2.Invertible.matrix (selected_identity cell reversed)
  change (bank.map cell reversed).matrix = Matrix2.identity at matrix
  have moved := (congrArg (fun matrix : Matrix2 Rational => Point.Vector.transform matrix vector) matrix).trans
    (Point.Vector.transform_identity vector)
  have same := common.ray_congr
    (first := Seam.referenceCorner (owner := Quadrilateral.disk)
      (Seam.targetCorner (surface := Quadrilateral.surface) cell reversed).face)
    rfl moved (Point.Vector.transform_nonzero (bank.map cell reversed) vector nonzero) nonzero
  exact same.symm.trans (bank.ray_phase cell reversed vector nonzero)

/-- The same complete original face frame reads any actual vector through its retained conjugated reference cache. -/
public theorem ray_coordinates (face : Fin 2) (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (common.ray (Seam.referenceCorner (owner := Quadrilateral.disk) face) vector nonzero).value =
      let image := Point.Vector.transform baseMatrix vector
      Direction.normalizedPair (phaseFactors.get face * (⟨image.x, image.y⟩ : Pair Rational 1)) := by
  have actual := common.ray_frame_value (Seam.referenceCorner (owner := Quadrilateral.disk) face)
    (frames.get face) vector nonzero
  have phase := (phase_original face).trans (congrArg Pair.conjugate (reference_pair face))
  apply actual.trans
  rewrite [frame_matrix, reference.edgeVector_eq, phase]
  rfl

/-- Each actual source-side vector is nonzero independently of any scan or winding conclusion. -/
public theorem velocity_nonzero (side : Fin 4) : sourceVelocities.get side ≠ (⟨0, 0⟩ : Point Rational) := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> decide

/-- The original reference phase and genuine nonidentity base Jacobian keep every physical tangent ray nonzero. -/
private theorem base_nonzero (side : Fin 4) :
    let image := Point.Vector.transform baseMatrix (sourceVelocities.get side)
    phaseFactors.get (Source.face side) * (⟨image.x, image.y⟩ : Pair Rational 1) ≠ 0 := by
  rewrite [NativeFrame.phase_value, Endpoints.face_value, base_matrix_value]
  rcases side_cases side with rfl | rfl | rfl | rfl <;> decide

/-- The complete saved whole-side base curve reads its native original face ray at every parameter.

The same original filling edge and its actual positive clearing square
remain retained. This full-parameter equation does not identify a signed
lift or erase any inter-face transition.
-/
private theorem base_ray (side : Fin 4) (time : Rational) :
    Direction.normalizedPair
        (phaseFactors.get (Source.face side) * Path.value ((sideWhole.get side).edges 3) (1 : Rational) time) =
      (common.ray (Seam.referenceCorner (owner := Quadrilateral.disk) (Source.face side))
        (sourceVelocities.get side) (velocity_nonzero side)).value := by
  have retained := base_curve side time
  change phaseFactors.get (Source.face side) * Path.value ((sideWhole.get side).edges 3) (1 : Rational) time =
    Pair.scale (baseSquare side time)
      (phaseFactors.get (Source.face side) *
        (⟨(Point.Vector.transform baseMatrix (sourceVelocities.get side)).x,
          (Point.Vector.transform baseMatrix (sourceVelocities.get side)).y⟩ : Pair Rational 1)) at retained
  apply (congrArg Direction.normalizedPair retained).trans
  exact (congrArg Direction.value (Direction.ofPair_scale (baseSquare side time) (base_square_positive side time)
    _ (base_nonzero side))).trans (ray_coordinates (Source.face side) _ (velocity_nonzero side)).symm

end Jacobian.Boundary.SurfaceReference.NativeFrame.Crossings

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
