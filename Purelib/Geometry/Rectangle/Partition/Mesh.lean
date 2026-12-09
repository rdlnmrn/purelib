module

public import Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary
public import Purelib.Topology.Mesh.CoordinateTriangulation
public import Purelib.Geometry.Rational.Box.Content
public import Purelib.Polynomial.Geometry.Grid.CellBoundary
import Purelib.Data.List.Attach
import Purelib.Data.List.Map
import Purelib.Data.List.Append
import Purelib.Data.List.Flatten
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Coordinate meshes retaining original parent rectangles

Each refined leaf retains its actual original parent and exact box
refinement. The materialized coordinate mesh keeps their ordered triangle
bank, shared vertex indices and finite incidence cancellation. Its area
and boundary readbacks refer to those same original parent rectangles.
-/

public section

namespace Purelib.Geometry.Rectangle.Partition

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.List
open Purelib.Geometry.Rational
open Purelib.Topology.Polygon.Stokes
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Algebra.FiniteSum
open Purelib.Polynomial.Geometry.Grid

namespace Mesh

variable {Parent : Type}

set_option genInjectivity false in
/-- A proper refined rectangle retaining its exact original parent and box refinement. -/
structure Leaf (parentBox : Parent → Box) where
  /-- The same original parent owning this refined rectangle. -/
  parent : Parent
  /-- The actual retained refining box. -/
  box : Box
  /-- The retained box refines its same original parent's rectangle. -/
  refines : box.Refines (parentBox parent)
  /-- The retained box has strictly ordered coordinate bounds. -/
  proper : box.Proper

constructive_injectivity Leaf

namespace Leaf

variable {parentBox : Parent → Box}

/-- Subdivide an original parent rectangle into ordered proper leaves retaining that same parent. -/
@[expose] def refine (parent : Parent) (proper : (parentBox parent).Proper) (depth : Nat) : List (Leaf parentBox) :=
  (PreparedBoxPartitions.cells depth (parentBox parent)).attach.map fun child =>
    ⟨parent, child.val, PreparedBoxPartitions.cells_refine depth (parentBox parent) child.property,
      PreparedBoxPartitions.cells_proper depth proper child.property⟩

/-- The refined leaf bank reads back the same original parent's exact dyadic box spine. -/
theorem refine_boxes (parent : Parent) (proper : (parentBox parent).Proper) (depth : Nat) :
    ((refine parent proper depth).map Leaf.box) = PreparedBoxPartitions.cells depth (parentBox parent) := by
  rw [refine, Map.map_map]
  exact Data.List.attach_map_subtype_val _

end Leaf

/-- Concatenate each original parent's ordered dyadic leaves while retaining every original parent occurrence. -/
@[expose] def refineParents {parentBox : Parent → Box} (proper : ∀ parent, (parentBox parent).Proper) (depth : Nat) :
    List Parent → List (Leaf parentBox)
  | [] => []
  | parent :: rest => Leaf.refine parent (proper parent) depth ++ refineParents proper depth rest

/-- Complete leaf readback preserves the original parent order and each parent's original dyadic cell block. -/
theorem refineParents_boxes {parentBox : Parent → Box} (proper : ∀ parent, (parentBox parent).Proper)
    (depth : Nat) (parents : List Parent) :
    (refineParents proper depth parents).map Leaf.box =
      parents.flatMap (fun parent => PreparedBoxPartitions.cells depth (parentBox parent)) := by
  induction parents with
  | nil => rfl
  | cons parent rest ih => rw [refineParents, Map.map_append, Leaf.refine_boxes, ih]; rfl

/-- Dyadic refinement contributes four to the depth cells per original parent occurrence. -/
theorem refined_length (parentBox : Parent → Box) (depth : Nat) (parents : List Parent) :
    (parents.flatMap (fun parent => PreparedBoxPartitions.cells depth (parentBox parent))).length =
      4 ^ depth * parents.length := by
  induction parents with
  | nil => exact (Nat.mul_zero _).symm
  | cons parent rest ih =>
      simp only [Flatten.flatMap_cons, Append.length_append, PreparedBoxPartitions.cells_length, ih, List.length_cons]
      rw [Nat.mul_add, Nat.mul_one]
      omega0

/-- The refined box spine retains exactly the original parent rectangles' total content. -/
theorem refined_content (parentBox : Parent → Box) (depth : Nat) (parents : List Parent) :
    PreparedBoxPartitions.sumCells Box.Content.boxContent
      (parents.flatMap (fun parent => PreparedBoxPartitions.cells depth (parentBox parent))) =
    PreparedBoxPartitions.sumCells Box.Content.boxContent (parents.map parentBox) := by
  induction parents with
  | nil => rfl
  | cons parent rest ih =>
      rw [Flatten.flatMap_cons, PreparedBoxPartitions.sumCells_append, PreparedBoxPartitions.cells_content, ih]
      rfl

/-- Refined box boundaries read back as the same original parents' depth-subdivided boundaries. -/
theorem refined_boundary (parentBox : Parent → Box) (primitive : Gaussian.Basic.Canonical → PrimitivePoint)
    (depth : Nat) (parents : List Parent) :
    PreparedBoxBoundary.sumBoxBoundaries primitive
      (parents.flatMap (fun parent => PreparedBoxPartitions.cells depth (parentBox parent))) =
    CellBoundary.sumValues
      (fun parent => PreparedBoxBoundary.rectangleBoundary primitive depth (parentBox parent)) parents := by
  induction parents with
  | nil => rfl
  | cons parent rest ih =>
      rw [Flatten.flatMap_cons, PreparedBoxBoundary.sumBoxBoundaries_append,
        PreparedBoxBoundary.sumBoxBoundaries_cells, ih]
      rfl

end Mesh

set_option genInjectivity false in
/-- An incidence-certified coordinate mesh retaining its original owner and parent rectangle bank.

The owner and exact parent spine remain indices. Each leaf retains an
original parent, and the mesh is indexed by the actual leaf triangles.
The total area cache retains its exact content readback on that same spine.
-/
structure Mesh {Owner Parent : Type} (owner : Owner) (parents : List Parent) (parentBox : Parent → Box)
    (depth : Nat) where
  /-- The retained ordered refined leaves and their original parents. -/
  leaves : List (Mesh.Leaf parentBox)
  /-- The leaf boxes are the exact original parents' depth-refined box spine. -/
  boxes_eq : leaves.map Mesh.Leaf.box =
    parents.flatMap (fun parent => PreparedBoxPartitions.cells depth (parentBox parent))
  /-- The shared-index triangulation on those same actual retained leaf triangles. -/
  mesh : Topology.Mesh.CoordinateTriangulation (PreparedBoxTriangulation.boxTriangles (leaves.map Mesh.Leaf.box))
  /-- The retained total rational coordinate area. -/
  area : Fraction.Rational
  /-- The area cache reads the actual retained leaf boxes. -/
  area_eq : area = PreparedBoxPartitions.sumCells Box.Content.boxContent (leaves.map Mesh.Leaf.box)

constructive_injectivity Mesh

namespace Mesh

variable {Owner Parent : Type} {owner : Owner} {parents : List Parent} {parentBox : Parent → Box} {depth : Nat}

/-- Read the actual horizontal and vertical primitive boundary programs at the retained dyadic depth. -/
@[expose] def primitiveEdges (primitive : Gaussian.Basic.Canonical → PrimitivePoint) (depth : Nat) :
    CellBoundary.EdgeValues :=
  ⟨fun left right y => PreparedBoxBoundary.horizontalBoundary primitive depth left right y,
    fun x bottom top => PreparedBoxBoundary.verticalBoundary primitive depth bottom top x⟩

/-- Build one coordinate mesh from the same original owner and ordered proper parent rectangles.

The dyadic leaves, triangle bank and shared vertex indices are materialized
once. The original parent content supplies the area cache, with its exact
refinement readback retained in the same mesh.
-/
@[expose] def build (owner : Owner) (parents : List Parent) (parentBox : Parent → Box)
    (proper : ∀ parent, (parentBox parent).Proper) (depth : Nat) : Mesh owner parents parentBox depth :=
  let leaves := refineParents proper depth parents
  { leaves := leaves
    boxes_eq := refineParents_boxes proper depth parents
    mesh := Topology.Mesh.CoordinateTriangulation.build
      (PreparedBoxTriangulation.boxTriangles (leaves.map Leaf.box))
    area := PreparedBoxPartitions.sumCells Box.Content.boxContent (parents.map parentBox)
    area_eq := by rw [refineParents_boxes, refined_content] }

/-- The retained mesh has four to the depth leaves for each original parent occurrence. -/
theorem leafCount (surface : Mesh owner parents parentBox depth) :
    surface.leaves.length = 4 ^ depth * parents.length := by
  have lengths := congrArg List.length surface.boxes_eq
  rw [Map.length_map, refined_length] at lengths
  exact lengths

/-- The retained mesh has two triangles for every original refined leaf. -/
theorem faceCount (surface : Mesh owner parents parentBox depth) :
    (PreparedBoxTriangulation.boxTriangles (surface.leaves.map Leaf.box)).length =
      2 * (4 ^ depth * parents.length) := by
  rw [PreparedBoxTriangulation.boxTriangles_length, Map.length_map, surface.leafCount]

/-- The retained mesh area equals the original parent rectangles' total content. -/
theorem area_eq_parents (surface : Mesh owner parents parentBox depth) :
    surface.area = PreparedBoxPartitions.sumCells Box.Content.boxContent (parents.map parentBox) := by
  rw [surface.area_eq, surface.boxes_eq, refined_content]

/-- Every retained mesh triangle has strictly positive coordinate area. -/
theorem faceArea_positive (surface : Mesh owner parents parentBox depth)
    (index : Fin (PreparedBoxTriangulation.boxTriangles (surface.leaves.map Leaf.box)).length) :
    0 < coordinateTriangleArea
      (surface.mesh.coordinate (surface.mesh.triangulation.faces index).first)
      (surface.mesh.coordinate (surface.mesh.triangulation.faces index).second)
      (surface.mesh.coordinate (surface.mesh.triangulation.faces index).third) := by
  have coordinates := surface.mesh.face_coordinates index
  rw [coordinates.1, coordinates.2.1, coordinates.2.2]
  apply PreparedBoxTriangulation.boxTriangles_positive _ ?_ (List.getElem_mem _)
  intro box member
  obtain ⟨leaf, _, equal⟩ := Map.mem_map.mp member
  rw [← equal]
  exact leaf.proper

/-- The exact indexed sum of the actual retained triangle areas is the original mesh area cache. -/
theorem areaSum_eq (surface : Mesh owner parents parentBox depth) :
    Fin.sumFin (fun index => coordinateTriangleArea
      (surface.mesh.coordinate (surface.mesh.triangulation.faces index).first)
      (surface.mesh.coordinate (surface.mesh.triangulation.faces index).second)
      (surface.mesh.coordinate (surface.mesh.triangulation.faces index).third)) = surface.area := by
  calc
    _ = Fin.sumFin (fun index : Fin (PreparedBoxTriangulation.boxTriangles (surface.leaves.map Leaf.box)).length =>
        PreparedBoxTriangulation.coordinateArea
          ((PreparedBoxTriangulation.boxTriangles (surface.leaves.map Leaf.box))[index.val]'index.isLt)) := by
      apply Fin.sumFin_congr
      intro index
      have coordinates := surface.mesh.face_coordinates index
      rw [coordinates.1, coordinates.2.1, coordinates.2.2]
      rfl
    _ = PreparedBoxTriangulation.sumTriangleAreas
        (PreparedBoxTriangulation.boxTriangles (surface.leaves.map Leaf.box)) :=
      (PreparedBoxTriangulation.sumTriangleAreas_eq_sumFin _).symm
    _ = _ := (PreparedBoxTriangulation.boxTriangles_areaSum _).trans surface.area_eq.symm

/-- The triangulation boundary equals the depth-subdivided boundaries of the same original parent rectangles. -/
theorem boundary_eq_parents (surface : Mesh owner parents parentBox depth)
    (primitive : Gaussian.Basic.Canonical → PrimitivePoint) :
    edgeListArea (fun vertex => primitive (surface.mesh.coordinate vertex)) surface.mesh.triangulation.boundary =
      CellBoundary.sumValues
        (fun parent => PreparedBoxBoundary.rectangleBoundary primitive depth (parentBox parent)) parents := by
  rw [← surface.mesh.wedgeSum_eq_boundaryArea]
  calc
    _ = Fin.sumFin (fun index : Fin (PreparedBoxTriangulation.boxTriangles (surface.leaves.map Leaf.box)).length =>
        PreparedBoxBoundary.coordinateWedge primitive
          ((PreparedBoxTriangulation.boxTriangles (surface.leaves.map Leaf.box))[index.val]'index.isLt)) := by
      apply Fin.sumFin_congr
      intro index
      have coordinates := surface.mesh.face_coordinates index
      change triangleWedgeArea
        (primitive (surface.mesh.coordinate (surface.mesh.triangulation.faces index).first))
        (primitive (surface.mesh.coordinate (surface.mesh.triangulation.faces index).second))
        (primitive (surface.mesh.coordinate (surface.mesh.triangulation.faces index).third)) = _
      rewrite [coordinates.1, coordinates.2.1, coordinates.2.2]
      exact Eq.refl _
    _ = PreparedBoxBoundary.sumCoordinateWedges primitive
        (PreparedBoxTriangulation.boxTriangles (surface.leaves.map Leaf.box)) :=
      (PreparedBoxBoundary.sumCoordinateWedges_eq_sumFin _ _).symm
    _ = PreparedBoxBoundary.sumBoxBoundaries primitive (surface.leaves.map Leaf.box) :=
      PreparedBoxBoundary.sumCoordinateWedges_boxTriangles _ _
    _ = _ := by rw [surface.boxes_eq, refined_boundary]

end Mesh

end Purelib.Geometry.Rectangle.Partition
