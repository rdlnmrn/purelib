module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFace.Coverage
public import Purelib.Geometry.Surfaces.Implicit.Jet.Polynomial
import Purelib.Geometry.Plane.Point.Affine
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Secants
import Purelib.Geometry.Surfaces.Triangulation.AffineCut
import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Coordinates
import Purelib.Geometry.Triangles.BoxRefinement.StrictOverlap

/-! # Cover an original section face along one retained ambient axis -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut (sum_cyclic trianglePosition)
open Purelib.Geometry.Triangles (LiesOnTriangle)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.BoxRefinement.RectangleCover (TriangleScan)
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

variable {box : Box} {leftInput rightInput : SectionInput box} {equation : Sparse Rational 3}
  {left : Prepared leftInput equation} {right : Prepared rightInput equation}

/-- The two original transverse coordinates in the positive cyclic order at the specified axis. -/
@[expose] public def axisTag (axis : Fin 3) (position : Vector3 Rational) : Canonical :=
  ⟨spatialCoordinate position (graphAxes axis).t, spatialCoordinate position (graphAxes axis).r⟩

/-- Read the actual ordered corners of an original section face in the two transverse coordinates. -/
@[expose] public def axisFaceChart (prepared : Prepared rightInput equation) (axis : Fin 3)
    (face : Fin prepared.flat.faceCount) : CoordinateTriangle :=
  let corner := fun slot => axisTag axis (rightFaceCorners prepared face slot)
  ⟨corner 0, corner 1, corner 2⟩

/-- The spatial coordinate of an original weighted triangle position is its finite weighted sum. -/
private theorem spatialCoordinate_triangle (corners : Fin 3 → Vector3 Rational)
    (weights : Fin 3 → Rational) (axis : Fin 3) :
    spatialCoordinate (trianglePosition corners weights) axis =
      sumFin (fun slot => weights slot * spatialCoordinate (corners slot) axis) := by
  rcases (by decide +kernel : ∀ slot : Fin 3, slot = 0 ∨ slot = 1 ∨ slot = 2) axis with rfl | rfl | rfl <;> rfl

/-- Transverse projection reads the same three affine coefficients before and after projection. -/
private theorem axisTag_position (prepared : Prepared rightInput equation) (axis : Fin 3)
    (face : Fin prepared.flat.faceCount) (weights : Fin 3 → Rational) :
    let chart := axisFaceChart prepared axis face
    Affine.affineCombinationThree (weights 0) (point chart.first) (weights 1) (point chart.second)
      (weights 2) (point chart.third) = point (axisTag axis (prepared.linearPosition face weights)) := by
  have read (coordinate : Fin 3) :
      spatialCoordinate (prepared.linearPosition face weights) coordinate =
        weights 0 * spatialCoordinate (rightFaceCorners prepared face 0) coordinate +
        weights 1 * spatialCoordinate (rightFaceCorners prepared face 1) coordinate +
        weights 2 * spatialCoordinate (rightFaceCorners prepared face 2) coordinate := by
    rw [prepared.linearPosition_coordinates]
    change spatialCoordinate (trianglePosition (rightFaceCorners prepared face) weights) coordinate = _
    rw [spatialCoordinate_triangle, sum_cyclic _ 0]
    rfl
  apply Point.ext
  · exact (read (graphAxes axis).t).symm
  · exact (read (graphAxes axis).r).symm

/-- Read the projected membership of any normalized convex point of one original section face. -/
public theorem axisFaceChart_contains (prepared : Prepared rightInput equation) (axis : Fin 3)
    (face : Fin prepared.flat.faceCount) (weights : Fin 3 → Rational)
    (nonnegative : ∀ slot, 0 ≤ weights slot) (total : sumFin weights = 1) :
    FaceContains (prepared.axisFaceChart axis face) (point (axisTag axis (prepared.linearPosition face weights))) := by
  have ordered : weights 0 + weights 1 + weights 2 = 1 := (sum_cyclic weights 0).symm.trans total
  exact LiesOnTriangle.ofWeights _ _ _ _ (weights 0) (weights 1) (weights 2) (nonnegative 0)
    (nonnegative 1) (nonnegative 2) ordered (axisTag_position prepared axis face weights)

/-- Recover the normalized convex row of a point in the actual projected original face.

The witness is computed by the original rational containment decision.
Its spatial readback is exact in both projected coordinates.
-/
public def axisFaceWeights (prepared : Prepared rightInput equation) (axis : Fin 3)
    (face : Fin prepared.flat.faceCount) (query : Canonical)
    (present : FaceContains (prepared.axisFaceChart axis face) (point query)) :
    { row : { weight : Fin 3 → Rational // (∀ slot, 0 ≤ weight slot) ∧ sumFin weight = 1 } //
      axisTag axis (prepared.linearPosition face row.val) = query } := by
  let saved := StrictOverlap.memberWeights present
  let targetWeights : Fin 3 → Rational :=
    Fin.cases saved.firstWeight (Fin.cases saved.secondWeight (fun _ => saved.thirdWeight))
  have targetNonnegative (slot : Fin 3) : 0 ≤ targetWeights slot := by
    rcases (by decide +kernel : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2) slot with rfl | rfl | rfl
    · exact saved.firstNonnegative
    · exact saved.secondNonnegative
    · exact saved.thirdNonnegative
  have targetTotal : sumFin targetWeights = 1 := (sum_cyclic targetWeights 0).trans saved.normalized
  let exactPoint := (axisTag_position prepared axis face targetWeights).symm.trans saved.readback
  refine ⟨⟨targetWeights, targetNonnegative, targetTotal⟩, ?_⟩
  exact Canonical.ext (congrArg Point.x exactPoint) (congrArg Point.y exactPoint)

set_option genInjectivity false in
/-- A finite cover of one original source face by the actual projected target face occurrences.

Both preparations are for the same original equation. Each candidate
retains its original target index, and all rows use one shared axis.
The finite arrangement stores every actual covering child placement.
-/
public structure AxisFaceCover {count : Nat} (left : Prepared leftInput equation) (source : Fin left.flat.faceCount)
    (right : Prepared rightInput equation) (axis : Fin 3) (candidate : Fin count → Fin right.flat.faceCount) where
  /-- The actual common-coordinate planar arrangement, retaining all child placement attempts. -/
  scan : TriangleScan (fun index => right.axisFaceChart axis (candidate index)) (left.axisFaceChart axis source)
  /-- Every actual child was assigned to an original target face. -/
  covered : ∀ child, (scan.placements.get child).Complete

namespace AxisFaceCover

variable {count : Nat} {source : Fin left.flat.faceCount} {axis : Fin 3}
  {candidate : Fin count → Fin right.flat.faceCount}

set_option genInjectivity false in
/-- The actual coverage check or its first unresolved arrangement child. -/
public inductive Outcome (left : Prepared leftInput equation) (source : Fin left.flat.faceCount)
    (right : Prepared rightInput equation) (axis : Fin 3) (candidate : Fin count → Fin right.flat.faceCount) where
  /-- Every original source point is covered by the retained projected target triangles. -/
  | covered (ready : AxisFaceCover left source right axis candidate)
  /-- The indexed original arrangement child has no accepted placement in the supplied bank. -/
  | unresolved
      (scan : TriangleScan (fun index => right.axisFaceChart axis (candidate index)) (left.axisFaceChart axis source))
      (child : Fin scan.work.leaves.length) (missing : ¬ (scan.placements.get child).Complete)

/-- Build and verify the exact projected cover by the supplied original candidate occurrences. -/
public def inspect (left : Prepared leftInput equation) (source : Fin left.flat.faceCount)
    (right : Prepared rightInput equation) (axis : Fin 3) (candidate : Fin count → Fin right.flat.faceCount) :
    Outcome left source right axis candidate :=
  let scan := TriangleScan.inspect (fun index => right.axisFaceChart axis (candidate index))
    (left.axisFaceChart axis source)
  match scan.verify with
  | .covered complete => .covered ⟨scan, complete⟩
  | .unresolved child missing => .unresolved scan child missing

set_option genInjectivity false in
/-- Exact original target coordinates on the shared line through an original source point. -/
public structure Hit (query : Vector3 Rational) (right : Prepared rightInput equation) (axis : Fin 3)
    (candidate : Fin count → Fin right.flat.faceCount) where
  /-- Original occurrence in the supplied candidate bank. -/
  occurrence : Fin count
  /-- Nonnegative normalized coefficients of its actual original target face. -/
  weights : { row : Fin 3 → Rational // (∀ slot, 0 ≤ row slot) ∧ sumFin row = 1 }
  /-- The actual target point reads the same two original transverse coordinates. -/
  transverse : axisTag axis (right.linearPosition (candidate occurrence) weights.val) = axisTag axis query

namespace Hit

/-- Read the exact original target index of a retained hit. -/
@[expose] public def face {query : Vector3 Rational} (hit : Hit query right axis candidate) :
    Fin right.flat.faceCount :=
  candidate hit.occurrence

/-- Read the actual spatial point in the retained original target face. -/
@[expose] public def position {query : Vector3 Rational} (hit : Hit query right axis candidate) : Vector3 Rational :=
  right.linearPosition hit.face hit.weights.val

/-- Every ambient coordinate off the shared axis agrees with the original source point. -/
public theorem coordinate_eq {query : Vector3 Rational} (hit : Hit query right axis candidate) (coordinate : Fin 3)
    (off : coordinate ≠ axis) : spatialCoordinate hit.position coordinate = spatialCoordinate query coordinate := by
  rcases graphAxes_complete axis coordinate with first | last | normal
  · rw [first]
    exact congrArg Canonical.re hit.transverse
  · rw [last]
    exact congrArg Canonical.im hit.transverse
  · exact (off normal).elim

/-- Read convex weights at an actual original target occurrence, preserving the full transverse point. -/
public def ofMember {query : Vector3 Rational} (occurrence : Fin count)
    (present : FaceContains (right.axisFaceChart axis (candidate occurrence)) (point (axisTag axis query))) :
    Hit query right axis candidate := by
  let row := right.axisFaceWeights axis (candidate occurrence) (axisTag axis query) present
  exact ⟨occurrence, row.val, row.property⟩

end Hit

/-- Locate an arbitrary closed point of the original source face in an actual original target occurrence.

The computed weights and exact source/target agreement refer to the
same fixed original ambient axis and retained placement.
-/
public def locate (ready : AxisFaceCover left source right axis candidate)
    (sourceWeights : Fin 3 → Rational) (nonnegative : ∀ slot, 0 ≤ sourceWeights slot)
    (total : sumFin sourceWeights = 1) : Hit (left.linearPosition source sourceWeights) right axis candidate := by
  let query := left.linearPosition source sourceWeights
  let found := ready.scan.locate ready.covered (axisTag axis query)
    (left.axisFaceChart_contains axis source sourceWeights nonnegative total)
  exact Hit.ofMember found.val found.property

end AxisFaceCover

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
