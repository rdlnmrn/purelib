module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Triangle
public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Coordinates
import Purelib.Geometry.Space.Tetrahedron.Orientation

/-! # Original section faces of sampled zero triangles

The exact barycenter selects a face from the original local section
inventory. The same face's signed inverse coordinates test all three
original corners and retain the actual violated edge when a corner
falls across an original section seam.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (TriangleLocation)
open Purelib.Geometry.Space.Face (Chart)
open Purelib.Geometry.Space.Tetrahedron (SectionCoordinates referenceDeterminant_normal)
open Purelib.Geometry.Surfaces.Triangulation
open AffineCut (CoordinateInspection Coordinates triangleEdge)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation (Corner)
open SectionVolume (TriangleTransfer ZeroTriangle)

variable {box : Box} {equation : Sparse Rational 3} {partition : box.Partition} {input : SectionInput box}
  {volume : SectionVolume equation partition} {right : Prepared input equation} {leaf : Fin partition.leaves.length}
  {points : Fin 3 → Fin 3 → Rational} {proper : box.Proper} {direction : Fin 3 → Rational}
  {original : TriangleLocation partition leaf points}

set_option genInjectivity false in
/-- The original right section face selected by the transferred triangle's exact barycenter. -/
public structure TargetFace (right : Prepared input equation)
    (saved : ZeroTriangle right.sections proper) where
  /-- The original local triangle of the exact target tetrahedron occurrence. -/
  triangle : Fin (right.inventories.get saved.target.cell).faceCount
  /-- The actual barycenter has exact normalized convex weights in this local face. -/
  center : SectionCoordinates saved.target.val.barycentric
    ((right.inventories.get saved.target.cell).originalCorner triangle)

namespace TargetFace

variable {saved : ZeroTriangle right.sections proper}

/-- Use the original inventory's exact linear-point locator at the transferred barycenter. -/
public def choose (saved : ZeroTriangle right.sections proper) :
    TargetFace right saved := by
  let cell := saved.target.cell
  let index := saved.target.val.index
  let values := fun vertex => right.samples.values.get (right.ambient.proposal.corner cell vertex)
  let readings := ((right.sections.get saved.targetLeaf).get index).readings
  let point := saved.target.val.barycentric
  have known : point.affine readings.value = 0 := saved.barycenter_zero
  have reads (vertex : Fin 4) : values vertex = readings.value vertex :=
    (right.samples.readings_value saved.targetLeaf index vertex).symm.trans
      (congrArg (fun bank => bank.value vertex) (right.inspection.readings saved.targetLeaf index).symm)
  have zero : point.affine values = 0 :=
    (sumFin_congr (fun vertex => congrArg (fun value => point.weight vertex * value) (reads vertex))).trans known
  let picked := (right.inventories.get cell).locateOriginal point zero
  exact ⟨picked.1, picked.2⟩

/-- The exact global face occurrence belonging to this original local triangle. -/
@[expose] public def index (face : TargetFace right saved) : Fin right.flat.faceCount :=
  (right.flat.position saved.target.cell face.triangle).val

/-- The global occurrence retains the actual local triangle's original cyclic keys. -/
public theorem keys_eq (face : TargetFace right saved) :
    right.flat.source face.index = (right.inventories.get saved.target.cell).keys face.triangle :=
  (right.flat.position saved.target.cell face.triangle).property.1

/-- The three original target-section vertices in their checked cyclic order. -/
@[expose] public def corners (face : TargetFace right saved) (slot : Fin 3) : Vector3 Rational :=
  (right.flat.source face.index slot).position right.ambient.proposal.positions

/-- The selected original right face has the nonzero cross product certified by its original orientation. -/
public theorem nondegenerate (face : TargetFace right saved) :
    Vector3.cross (triangleEdge face.corners 1) (triangleEdge face.corners 2) ≠ ⟨0, 0, 0⟩ := by
  intro zero
  let inventory := right.inventories.get saved.target.cell
  obtain ⟨slot, orientation⟩ := inventory.outward face.triangle
  let reference := right.ambient.proposal.positions (right.ambient.proposal.corner
    saved.target.cell (inventory.order.forward slot))
  have vanishes : EdgeRoot.faceOrientation right.ambient.proposal.positions reference
      (inventory.keys face.triangle) = 0 := by
    rw [← face.keys_eq, EdgeRoot.faceOrientation, referenceDeterminant_normal]
    change Vector3.dot (Vector3.cross (triangleEdge face.corners 1) (triangleEdge face.corners 2))
      (Vector3.displacement reference (face.corners 0)) = 0
    rw [zero]
    exact Vector3.dot_zero_left _
  rcases orientation with above | below
  · exact above.2.ne' vanishes
  · exact below.2.ne vanishes

/-- A triangle's facet index determines the exact two opposite original directed edge keys. -/
public def facetEdge (face : TargetFace right saved) (facet : Fin 3) :
    EdgeRoot right.samples.values.get × EdgeRoot right.samples.values.get :=
  (right.flat.source face.index (Corner.nextPosition facet),
    right.flat.source face.index (Corner.previousPosition facet))

/-- Read the actual spatial corner from the unchanged transfer target. -/
public abbrev targetCorner (saved : TriangleTransfer volume right.sections proper original direction)
    (corner : Fin 3) : Vector3 Rational :=
  saved.targetImage.corner corner

/-- A retained successful coordinate row reads exactly the original right face position. -/
public theorem position_eq (face : TargetFace right saved) (corner : Fin 3)
    (coordinates : Coordinates face.corners (saved.corner corner)) :
    right.linearPosition face.index coordinates.val.val = saved.corner corner :=
  (right.linearPosition_coordinates face.index coordinates.val.val).trans coordinates.property

/-- Cache the signed coordinates of all three exact target corners in the selected original face. -/
public abbrev CornerBank (face : TargetFace right saved) :=
  DependentVector (fun corner : Fin 3 => CoordinateInspection face.corners (saved.corner corner))

set_option genInjectivity false in
/-- A checked right original face with all its exact attempted corner rows. -/
public structure Inspection (face : TargetFace right saved) where
  /-- All three inverse tests use the same original right face chart. -/
  corners : CornerBank face
  /-- A failed row refers to its retained exact violated facet or affine-plane obstruction. -/
  admission : Check (fun corner => CoordinateInspection.Located (corners.get corner))

/-- Check containment in the exact original right triangle selected by the transferred barycenter. -/
public def inspect (face : TargetFace right saved) : Inspection face :=
  let chart := Chart.ofEdges (triangleEdge face.corners 1) (triangleEdge face.corners 2) face.nondegenerate
  let corners := DependentVector.ofFn (fun corner =>
    AffineCut.inspectCoordinates face.corners chart (saved.corner corner))
  ⟨corners, Check.check (fun corner => CoordinateInspection.Located (corners.get corner))⟩

end TargetFace

/-- Select an original right section face for a checked zero triangle and inspect its three corners. -/
public def inspectTargetImage (saved : ZeroTriangle right.sections proper) :
    (face : TargetFace right saved) × face.Inspection :=
  let face := TargetFace.choose saved
  ⟨face, face.inspect⟩

/-- Inspect the original target image of a parallel transfer in its selected right section face. -/
public def inspectTargetFace (saved : TriangleTransfer volume right.sections proper original direction) :
    (face : TargetFace right saved.targetImage) × face.Inspection :=
  inspectTargetImage saved.targetImage

/-- Inspecting a parallel transfer uses the checked zero triangle that it actually reached. -/
public theorem inspectTargetFace_image (saved : TriangleTransfer volume right.sections proper original direction) :
    inspectTargetFace saved = inspectTargetImage saved.targetImage := (rfl)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
