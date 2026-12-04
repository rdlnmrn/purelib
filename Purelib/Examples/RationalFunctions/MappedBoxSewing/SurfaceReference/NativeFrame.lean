module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Core
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference

public import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Topology.Surface.Triangulation.Boundary
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Coordinates.BoundaryRows
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Holonomy
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Angular
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
public import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Gram
public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Topology.Surface.Triangulation.Edge
public import Purelib.Geometry.Surfaces.Triangulation.Face
public import Purelib.Geometry.Triangles.Metric
import Purelib.Geometry.Triangles.Metric.Direction
import Purelib.Algebra.Quadratic.Pair.Parameter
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
namespace Jacobian.Boundary.SurfaceReference.NativeFrame

open Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling (BoundaryCache)
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Turning (CommonParameter)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Geometry.Plane.Point.Vector (transform displacement)
open Purelib.Geometry.Rational.Plane.Turn

/-- Retain the missing native boundary-ray readings at their same original mesh-cell indices once. -/
@[expose] public def rays : VectorData (Direction (1 : Rational)) Quadrilateral.disk.boundary.length :=
  vectorOfFn fun cell => BoundaryCache.boundaryRay common cell

/-- Every native bounded read belongs to the same original planar reference, face and boundary occurrence. -/
public theorem ray_original (cell : Fin Quadrilateral.disk.boundary.length) :
    rays.get cell = BoundaryCache.boundaryRay common cell := vectorOfFn_apply _ cell

/-- Cache the two actual original face-reference edges in the same already retained frame coordinates once. -/
@[expose] public def referencePairs : VectorData (Pair Rational 1) 2 := vectorOfFn fun face =>
  let original := reference.realization.face face
  let image := transform (frames.get face).map.matrix (original.triangle.edgeVectorAt 0)
  ⟨image.x, image.y⟩

/-- Store the conjugated face-reference factors outside every physical-side or source callback. -/
@[expose] public def phaseFactors : VectorData (Pair Rational 1) 2 :=
  vectorOfFn fun face => (referencePairs.get face).conjugate

/-- The retained constant source frame keeps its genuine nonunit parameter factor at both original faces. -/
private theorem factor (face : Fin 2) : (common.maps.get face).factor = 2 :=
  CommonParameter.ofFrame_factor form face_form (by decide : (0 : Rational) < 1)
    change (by decide) frame face

/-- The original face-edge cache reads its true global mesh displacement under the saved nonidentity base Jacobian. -/
public theorem reference_pair (face : Fin 2) : referencePairs.get face =
    let occurrence : Corner Quadrilateral.disk := ⟨face, 0⟩
    let image := transform baseMatrix
      (displacement (positions occurrence.vertex) (positions occurrence.next.vertex))
    (⟨image.x, image.y⟩ : Pair Rational 1) := by
  have matrix := congrArg (fun matrix =>
    let image := transform matrix ((reference.realization.face face).triangle.edgeVectorAt 0)
    (⟨image.x, image.y⟩ : Pair Rational 1)) (frame_matrix face)
  have coordinate := congrArg (fun vector : Point Rational =>
    let image := transform baseMatrix vector
    (⟨image.x, image.y⟩ : Pair Rational 1))
    (reference.edgeVector_eq (⟨face, 0⟩ : Corner Quadrilateral.disk))
  exact (vectorOfFn_apply _ face).trans (matrix.trans coordinate)

/-- The exact conjugated phase cache retains that same complete original reference-edge pair. -/
public theorem phase_original (face : Fin 2) : phaseFactors.get face = (referencePairs.get face).conjugate :=
  vectorOfFn_apply _ face

/-- The native boundary ray reads its full two-vector frame product, including the actual reference-face phase.

The parameter-factor-two frame and both original mesh edge owners remain
retained. This pointwise value equation supplies no winding, source-output
or path-filling relation.
-/
private theorem ray_value (cell : Fin Quadrilateral.disk.boundary.length) :
    let occurrence := Quadrilateral.surface.incidence.corner (.boundary cell)
    let first : Corner Quadrilateral.disk := ⟨occurrence.face, 0⟩
    let initial := transform (frames.get occurrence.face).map.matrix
      (displacement (positions first.vertex) (positions first.next.vertex))
    let outgoing := transform (frames.get occurrence.face).map.matrix
      (displacement (positions occurrence.vertex) (positions occurrence.next.vertex))
    (rays.get cell).value = Direction.normalizedPair
      ((⟨initial.x, initial.y⟩ : Pair Rational 1).conjugate * ⟨outgoing.x, outgoing.y⟩) := by
  have actual := reference.edge_frame_value common
    (Quadrilateral.surface.incidence.corner (.boundary cell)).face 0
    (Quadrilateral.surface.incidence.corner (.boundary cell)).position
    (frames.get (Quadrilateral.surface.incidence.corner (.boundary cell)).face)
  have ray := (ray_original cell).trans (BoundaryCache.boundaryRay_original common cell)
  apply (congrArg (fun direction : Direction (1 : Rational) => direction.value) ray).trans
  exact actual

/-- Native face-reference normalization keeps the full saved conjugated factor before the global outgoing vector. -/
public theorem ray_factor (cell : Fin Quadrilateral.disk.boundary.length) :
    let occurrence := Quadrilateral.surface.incidence.corner (.boundary cell)
    let outgoing := transform baseMatrix
      (displacement (positions occurrence.vertex) (positions occurrence.next.vertex))
    (rays.get cell).value = Direction.normalizedPair
      (phaseFactors.get occurrence.face * (⟨outgoing.x, outgoing.y⟩ : Pair Rational 1)) := by
  have first := ray_value cell
  have phase := phase_original (Quadrilateral.surface.incidence.corner (.boundary cell)).face
  rewrite [reference_pair] at phase
  dsimp only at first ⊢
  rewrite [frame_matrix] at first
  rewrite [phase]
  exact first

/-- Both actual face-reference phases are derived from the same original mesh points and retained base matrix. -/
public theorem phase_value (face : Fin 2) : phaseFactors.get face =
    if face.val = 0 then (⟨1, -2⟩ : Pair Rational 1) else ⟨1, 0⟩ := by
  have actual := (phase_original face).trans (congrArg Pair.conjugate (reference_pair face))
  rewrite [base_matrix_value] at actual
  have closed (face : Fin 2) :
      (let occurrence : Corner Quadrilateral.disk := ⟨face, 0⟩
       let image := transform (⟨1, 0, 0, 2⟩ : Matrix2 Rational)
         (displacement (positions occurrence.vertex) (positions occurrence.next.vertex))
       (⟨image.x, image.y⟩ : Pair Rational 1)).conjugate =
        if face.val = 0 then (⟨1, -2⟩ : Pair Rational 1) else ⟨1, 0⟩ := by
    refine Fin.cases ?_ (fun index => Fin.cases ?_ (fun index => Fin.elim0 index) index) face
    all_goals decide
  exact actual.trans (closed face)

/-- The actual retained phase factors are nonzero, including the nonunit phase of the first face. -/
public theorem phase_nonzero (face : Fin 2) : phaseFactors.get face ≠ 0 := by
  rewrite [phase_value]
  by_cases first : face.val = 0
  · rewrite [ite_eq_left first]
    decide
  · rewrite [ite_eq_right first]
    decide

/-- The actual outgoing boundary edge is the retained oriented physical source velocity at that same cell. -/
private theorem outgoing_vector (side : Fin 4) :
    let occurrence := Quadrilateral.surface.incidence.corner (.boundary (boundaryCells.get side))
    displacement (positions occurrence.vertex) (positions occurrence.next.vertex) = sourceVelocities.get side := by
  have actual := congrArg₂ displacement (boundary_start side) (boundary_finish side)
  have scalar : displacement (⟨(starts.get side).re, (starts.get side).im⟩ : Point Rational)
      ⟨(finishes.get side).re, (finishes.get side).im⟩ = sourceVelocities.get side := by
    rcases side_cases side with rfl | rfl | rfl | rfl <;> decide
  exact actual.trans scalar

/-- The native original boundary ray retains its actual face phase before the same physical source-side vector. -/
private theorem side_ray (side : Fin 4) :
    let occurrence := Quadrilateral.surface.incidence.corner (.boundary (boundaryCells.get side))
    let image := transform baseMatrix (sourceVelocities.get side)
    (rays.get (boundaryCells.get side)).value = Direction.normalizedPair
      (phaseFactors.get occurrence.face * (⟨image.x, image.y⟩ : Pair Rational 1)) := by
  have coordinate := congrArg (fun vector : Point Rational =>
    let image := transform baseMatrix vector
    Direction.normalizedPair
      (phaseFactors.get (Quadrilateral.surface.incidence.corner (.boundary (boundaryCells.get side))).face *
        (⟨image.x, image.y⟩ : Pair Rational 1))) (outgoing_vector side)
  exact (ray_factor (boundaryCells.get side)).trans coordinate

/-- The same complete saved base-side curve keeps its original positive clearing square after the actual face phase.

The original whole-side edge and all its independent scan and filling
parents are retained. The equation concerns every actual parameter value;
it supplies no winding, source-output or global balance conclusion.
-/
public theorem base_curve (side : Fin 4) (time : Rational) :
    let occurrence := Quadrilateral.surface.incidence.corner (.boundary (boundaryCells.get side))
    let image := transform baseMatrix (sourceVelocities.get side)
    phaseFactors.get occurrence.face * Path.value ((sideWhole.get side).edges 3) (1 : Rational) time =
      Pair.scale (baseSquare side time)
        (phaseFactors.get occurrence.face * (⟨image.x, image.y⟩ : Pair Rational 1)) := by
  dsimp only
  rewrite [base_side_value, reference_ray]
  exact Pair.mul_scale _ _ _

end Jacobian.Boundary.SurfaceReference.NativeFrame

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
