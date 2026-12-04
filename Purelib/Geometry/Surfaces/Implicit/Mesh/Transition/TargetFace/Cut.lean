module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFace
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.TriangleProjectionPlane
public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Facet
public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Sweep
import Purelib.Geometry.Space.Tetrahedron.Fiber.Tangent.Frame
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Transfer the original right-face edge back to its exact source plane -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.TargetFace

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat.Fraction (Rational mul_left_cancel_of_nonzero)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra
  (TriangleLocation trianglePoint triangleBarycenter triangleBarycenter_eq
    triangleCorners_above_of_side vertices_mkDivMod)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.Geometry.Surfaces.Triangulation
open AffineCut (AffineCoordinates OnSide facetPlane level level_trianglePosition triangleEdge trianglePosition)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open SectionVolume (TriangleTransfer ZeroTriangle)

variable {box : Box} {equation : Sparse Rational 3} {partition : box.Partition} {input : SectionInput box}
  {volume : SectionVolume equation partition} {right : Prepared input equation} {leaf : Fin partition.leaves.length}
  {points : Fin 3 → Fin 3 → Rational} {proper : box.Proper} {direction : Fin 3 → Rational}
  {original : TriangleLocation partition leaf points}
  {saved : TriangleTransfer volume right.sections proper original direction}

/-- Read a finite ambient coordinate function as its original vector. -/
@[expose] public def spatialVector (point : Fin 3 → Rational) : Vector3 Rational := ⟨point 0, point 1, point 2⟩

/-- The exact coordinates of a spatial vector reconstruct that vector. -/
private theorem spatialVector_read (point : Vector3 Rational) : spatialVector (spatialCoordinate point) = point := by
  cases point
  rfl

/-- The indexed ambient positions and original target tetrahedron read the same barycentric point. -/
private theorem position_inCell (image : ZeroTriangle right.sections proper) (point : Barycentric) :
    point.position (fun slot => right.ambient.proposal.positions
      (right.ambient.proposal.corner image.target.cell slot)) =
      point.position ((input.partition.leaves.get image.targetLeaf).tetrahedronVertices image.target.val.index) := by
  let ambient := fun slot => right.ambient.proposal.positions (right.ambient.proposal.corner image.target.cell slot)
  let vertices := (input.partition.leaves.get image.targetLeaf).tetrahedronVertices image.target.val.index
  have vertex (slot : Fin 4) : ambient slot = vertices slot :=
    (right.ambient.vertex_eq image.target.cell slot).trans
      (congrFun (vertices_mkDivMod input.partition image.targetLeaf image.target.val.index) slot)
  have reads (axis : Vector3 Rational → Rational) : sumFin (fun slot => point.weight slot * axis (ambient slot)) =
      sumFin (fun slot => point.weight slot * axis (vertices slot)) :=
    sumFin_congr (fun slot => congrArg (fun position => point.weight slot * axis position) (vertex slot))
  change point.position ambient = point.position vertices
  exact Vector3.ext (reads Vector3.t) (reads Vector3.r) (reads Vector3.s)

/-- The original target affine extension vanishes at every original corner of the selected right face. -/
public theorem originalCorner_zero (face : TargetFace right saved.targetImage) (slot : Fin 3) :
    level (right.sections.affineExtensionPlane saved.targetLeaf saved.target.val.index) (face.corners slot) = 0 := by
  let cell := saved.target.cell
  let inventory := right.inventories.get cell
  let corner := face.corners slot
  let point := inventory.originalCorner face.triangle slot
  let index := saved.target.val.index
  let ext := right.sections.affineExtensionPlane saved.targetLeaf index
  have positioned : point.position ((input.partition.leaves.get saved.targetLeaf).tetrahedronVertices index) = corner :=
    (position_inCell saved.targetImage point).symm.trans
      ((inventory.originalCorner_position face.triangle slot).trans
        (congrArg (fun keys => (keys slot).position right.ambient.proposal.positions) face.keys_eq.symm))
  let target : (input.partition.leaves.get saved.targetLeaf).TetrahedronLocation (spatialCoordinate corner) :=
    ⟨index, point, positioned.trans (spatialVector_read corner).symm⟩
  have reads (vertex : Fin 4) : ((right.sections.get saved.targetLeaf).get index).readings.value vertex =
      right.samples.values.get (right.ambient.proposal.corner cell vertex) :=
    (congrArg (fun readings => readings.value vertex) (right.inspection.readings saved.targetLeaf index)).trans
      (right.samples.readings_value saved.targetLeaf index vertex)
  have zero : right.sections.affineValue ⟨saved.targetLeaf, target⟩ = 0 :=
    (sumFin_congr (fun vertex => congrArg (fun reading => point.weight vertex * reading) (reads vertex))).trans
      (inventory.originalCorner_zero face.triangle slot)
  calc
    _ = level ext (spatialVector (spatialCoordinate corner)) := congrArg (level ext) (spatialVector_read corner).symm
    _ = right.sections.affineExtension saved.targetLeaf index (spatialCoordinate corner) :=
      right.sections.affineExtensionPlane_level saved.targetLeaf index _
    _ = right.sections.affineValue ⟨saved.targetLeaf, target⟩ :=
      right.sections.affineExtension_eq_value proper saved.targetLeaf target
    _ = _ := zero

/-- An original nonzero tetrahedron slope is transverse to the actual selected right section face. -/
public theorem transverse_det (face : TargetFace right saved.targetImage)
    (transverse : right.sections.affineDirectionalSlope saved.targetLeaf saved.target.val.index direction ≠ 0) :
    Vector3.determinant (triangleEdge face.corners 1) (triangleEdge face.corners 2) (spatialVector direction) ≠ 0 := by
  intro zero
  let ray := spatialVector direction
  let ext := right.sections.affineExtensionPlane saved.targetLeaf saved.target.val.index
  let left := triangleEdge face.corners 1
  let rightward := triangleEdge face.corners 2
  have vanishes (slot : Fin 3) : (triangleEdge face.corners slot).dot ext.normal = 0 := by
    have read : (triangleEdge face.corners slot).dot ext.normal =
        level ext (face.corners slot) - level ext (face.corners 0) := by
      unfold triangleEdge level Vector3.dot Vector3.displacement
      ring1
    rw [read, face.originalCorner_zero slot, face.originalCorner_zero 0, sub_self]
  have slope : ray.dot ext.normal =
      right.sections.affineDirectionalSlope saved.targetLeaf saved.target.val.index direction :=
    (Vector3.dot_comm ray ext.normal).trans (right.sections.affineExtensionPlane_slope saved.targetLeaf _ direction)
  have compared := Barycentric.determinant_mul_covector left rightward ray ext.normal (vanishes 1) (vanishes 2)
  rw [zero, Vector3.zero_scale, slope] at compared
  apply face.nondegenerate
  apply Vector3.ext
  · exact mul_left_cancel_of_nonzero transverse ((congrArg Vector3.t compared).trans (mul_zero _).symm)
  · exact mul_left_cancel_of_nonzero transverse ((congrArg Vector3.r compared).trans (mul_zero _).symm)
  · exact mul_left_cancel_of_nonzero transverse ((congrArg Vector3.s compared).trans (mul_zero _).symm)

/-- Read the original spatial source corner corresponding to an exact transferred corner. -/
@[expose] public def sourceCorner (_saved : TriangleTransfer volume right.sections proper original direction)
    (slot : Fin 3) : Vector3 Rational := spatialVector (points slot)

/-- The exact source plane containing the reported original right edge along the unchanged transfer direction. -/
public def sourceCutPlane (face : TargetFace right saved.targetImage) (facet : Fin 3)
    (_ : right.sections.affineDirectionalSlope saved.targetLeaf saved.target.val.index direction ≠ 0) :
    Plane3 Rational :=
  facetPlane face.corners facet (spatialVector direction)

/-- The source cut coefficients depend only on the original target face, facet, and retained direction. -/
public theorem sourceCutPlane_eq_facetPlane (face : TargetFace right saved.targetImage) (facet : Fin 3)
    (transverse : right.sections.affineDirectionalSlope saved.targetLeaf saved.target.val.index direction ≠ 0) :
    face.sourceCutPlane facet transverse = facetPlane face.corners facet (spatialVector direction) := (rfl)

/-- The source plane level agrees with the exact target level at every actual transferred affine combination. -/
public theorem sourceCut_read (face : TargetFace right saved.targetImage) (facet : Fin 3)
    (transverse : right.sections.affineDirectionalSlope saved.targetLeaf saved.target.val.index direction ≠ 0)
    (weights : Fin 3 → Rational) :
    level (face.sourceCutPlane facet transverse) (trianglePosition (sourceCorner saved) weights) =
      level (face.sourceCutPlane facet transverse) (trianglePosition (targetCorner saved) weights) := by
  let source := trianglePosition (sourceCorner saved) weights
  let target := trianglePosition (targetCorner saved) weights
  let ray := spatialVector direction
  have displaced : target = source.add (ray.scale (saved.stepAt weights)) :=
    Vector3.ext (saved.pointAt_eq weights 0) (saved.pointAt_eq weights 1) (saved.pointAt_eq weights 2)
  exact (AffineCut.facetPlane_slide face.corners facet ray source (saved.stepAt weights)).symm.trans
    (congrArg (level (face.sourceCutPlane facet transverse)) displaced.symm)

/-- The signed right barycentric coordinate is the exact source plane level at the same transferred point. -/
public theorem sourceCut_weight (face : TargetFace right saved.targetImage) (facet : Fin 3)
    (transverse : right.sections.affineDirectionalSlope saved.targetLeaf saved.target.val.index direction ≠ 0)
    (weights : Fin 3 → Rational) (row : AffineCoordinates face.corners
      (trianglePosition (targetCorner saved) weights)) :
    level (face.sourceCutPlane facet transverse) (trianglePosition (sourceCorner saved) weights) = row.val.val facet :=
  (face.sourceCut_read facet transverse weights).trans
    (AffineCut.facetPlane_weight face.corners facet _ (face.transverse_det transverse) row)

/-- A negative retained corner row lies strictly outside the pulled-back right facet. -/
public theorem sourceCut_corner_weight (face : TargetFace right saved.targetImage) (facet slot : Fin 3)
    (transverse : right.sections.affineDirectionalSlope saved.targetLeaf saved.target.val.index direction ≠ 0)
    (row : AffineCoordinates face.corners (targetCorner saved slot)) :
    level (face.sourceCutPlane facet transverse) (sourceCorner saved slot) = row.val.val facet := by
  let source := sourceCorner saved slot
  let ray := spatialVector direction
  let plane := face.sourceCutPlane facet transverse
  have moved : targetCorner saved slot = source.add (ray.scale (saved.shift slot)) :=
    Vector3.ext (saved.moved slot 0) (saved.moved slot 1) (saved.moved slot 2)
  exact (AffineCut.facetPlane_slide face.corners facet ray source (saved.shift slot)).symm.trans
    ((congrArg (level plane) moved.symm).trans
      (AffineCut.facetPlane_weight face.corners facet ray (face.transverse_det transverse) row))

/-- The exact transferred barycenter reads the original selected right face using its retained entry. -/
public theorem center_position {image : ZeroTriangle right.sections proper} (face : TargetFace right image) :
    trianglePosition face.corners face.center.val =
      trianglePosition image.corner (fun _ => 1 / 3) := by
  let inventory := right.inventories.get image.target.cell
  let point := image.target.val.barycentric
  let actual := fun slot => right.ambient.proposal.positions (right.ambient.proposal.corner image.target.cell slot)
  have read : right.linearPosition face.index face.center.val = point.position actual := by
    rw [right.linearPosition_coordinates, face.keys_eq]
    exact (inventory.position_of_coordinates point face.triangle face.center).symm
  change trianglePosition face.corners face.center.val =
    spatialVector (trianglePoint image.targetPoints (fun _ => 1 / 3))
  calc
    _ = _ := (right.linearPosition_coordinates face.index face.center.val).symm.trans read
    _ = _ := (position_inCell image point).trans image.target.val.readback
    _ = _ := congrArg spatialVector (triangleBarycenter_eq image.targetPoints)

/-- A negative original right facet row gives an actual straddling source triangle.

The exact transferred barycenter has nonnegative weights in its
selected right face. If the three source corners were on one side,
this forces that facet weight to be nonnegative at every corner,
including the retained failed corner.
-/
public theorem sourceCut_straddles (face : TargetFace right saved.targetImage) (facet slot : Fin 3)
    (transverse : right.sections.affineDirectionalSlope saved.targetLeaf saved.target.val.index direction ≠ 0)
    (row : AffineCoordinates face.corners (targetCorner saved slot)) (negative : row.val.val facet < 0) :
    ¬ OnSide (face.sourceCutPlane facet transverse) (sourceCorner saved) := by
  intro side
  let middle := fun _ : Fin 3 => (1 : Rational) / 3
  have total : sumFin middle = 1 := by
    change sumFin (fun _ : Fin 3 => (1 : Rational) / 3) = 1
    decide +kernel
  let plane := face.sourceCutPlane facet transverse
  let levels := fun corner (_ : Fin 3) => level plane (sourceCorner saved corner)
  let center : AffineCoordinates face.corners (trianglePosition (targetCorner saved) middle) :=
    ⟨⟨face.center.val, face.center.property.2.1⟩, face.center_position⟩
  have centerLevel : level plane (trianglePosition (sourceCorner saved) middle) = face.center.val facet :=
    face.sourceCut_weight facet transverse middle center
  have average : triangleBarycenter levels 0 = face.center.val facet := by
    rw [triangleBarycenter_eq]
    exact (level_trianglePosition plane (sourceCorner saved) middle total).symm.trans centerLevel
  have nonnegative : 0 ≤ triangleBarycenter levels 0 := average.symm ▸ face.center.property.1 facet
  have fits : 0 ≤ level plane (sourceCorner saved slot) :=
    triangleCorners_above_of_side 0 nonnegative side slot
  exact negative.2 ((face.sourceCut_corner_weight facet slot transverse row) ▸ fits)

/-- A cut point has zero source level exactly when the corresponding right facet coordinate vanishes. -/
public theorem sourceCut_zero_iff (face : TargetFace right saved.targetImage) (facet : Fin 3)
    (transverse : right.sections.affineDirectionalSlope saved.targetLeaf saved.target.val.index direction ≠ 0)
    (weights : Fin 3 → Rational) (row : AffineCoordinates face.corners
      (trianglePosition (targetCorner saved) weights)) :
    level (face.sourceCutPlane facet transverse) (trianglePosition (sourceCorner saved) weights) = 0 ↔
      row.val.val facet = 0 := by
  rw [face.sourceCut_weight facet transverse weights row]

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.TargetFace
