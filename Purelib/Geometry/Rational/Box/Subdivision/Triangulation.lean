module

public import Purelib.Geometry.Rational.Box.Subdivision.Sewing
public import Purelib.Topology.Mesh.IndexedQuadrilaterals
public import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Data.Gaussian.Basic

/-! # The actual box-cut incidence before and after an elementary subdivision -/

namespace Purelib.Geometry.Rational.Box.CoordinateCut

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Polygon.Stokes (OrientedTriangle Triangulation)
open Purelib.Topology.Mesh.IndexedQuadrilaterals (IndexedQuadrilateral)
open Purelib.Topology.Mesh.EdgeCancellation (triangulateFaces)
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Rational.Box.Gaussian.Corners
  (lowerLeft lowerRight upperRight upperLeft sideStart sideFinish)

variable {box : Box}

/-- Retain both original child quadrilaterals with common seam vertices.

The original four corner indices remain those of the existing quadrilateral
disk. The two new indices are the actual cut's two joint vertices in
counterclockwise parent order.
-/
@[expose] public def quadrilateral : CoordinateCut box → Fin 2 → IndexedQuadrilateral 6
  | .vertical .. => Fin.cases ⟨0, 4, 5, 2⟩ (fun _ => ⟨4, 3, 1, 5⟩)
  | .horizontal .. => Fin.cases ⟨0, 3, 4, 5⟩ (fun _ => ⟨5, 4, 1, 2⟩)

/-- Each original and newly inserted common vertex retains its exact native position. -/
@[expose] public def vertex (cut : CoordinateCut box) : Fin 6 → Canonical :=
  Fin.cases (lowerLeft box) (Fin.cases (upperRight box) (Fin.cases (upperLeft box)
    (Fin.cases (lowerRight box) (Fin.cases (cut.splitJoint 0) (Fin.cases (cut.splitJoint 1) Fin.elim0)))))

/-- The indexed start and finish of every actual child edge read its exact original native endpoints. -/
public theorem edge_vertices (cut : CoordinateCut box) (child : Fin 2) (side : Fin 4) :
    let edge := (cut.quadrilateral child).boundaryEdge side
    cut.vertex edge.start = sideStart (cut.child child) side ∧
      cut.vertex edge.finish = sideFinish (cut.child child) side := by
  have children : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  have sides : ∀ index : Fin 4, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide
  rcases children child with rfl | rfl <;>
    rcases sides side with rfl | rfl | rfl | rfl <;> cases cut <;> exact ⟨rfl, rfl⟩

/-- The two actual internal occurrences have opposite orientations in the common indexed edge bank. -/
public theorem bank_edge (cut : CoordinateCut box) :
    (cut.quadrilateral 1).boundaryEdge (cut.bank 1) =
      ((cut.quadrilateral 0).boundaryEdge (cut.bank 0)).reverse := by
  cases cut <;> rfl

/-- Read the two common diagonals and retain the actual oriented faces of both children. -/
@[expose] public def faces (cut : CoordinateCut box) : Fin 4 → OrientedTriangle 6 :=
  let first := cut.quadrilateral 0
  let last := cut.quadrilateral 1
  Fin.cases first.firstTriangle (Fin.cases first.secondTriangle
    (Fin.cases last.firstTriangle (Fin.cases last.secondTriangle Fin.elim0)))

/-- Compute the actual indexed triangulation of the two child cells. -/
@[expose] public def triangulation (cut : CoordinateCut box) : Triangulation 6 4 :=
  triangulateFaces (cut.faces)

/-- Each elementary cut preserves the box disk's independent Euler count exactly.

The refined bank uses its own six vertices, boundary occurrences, paired
edge cells and four faces. The parent count comes from the separate
original quadrilateral disk.
-/
public theorem euler_preserved (cut : CoordinateCut box) :
    cut.triangulation.eulerCharacteristic = Quadrilateral.disk.eulerCharacteristic := by
  cases cut <;> rfl

end Purelib.Geometry.Rational.Box.CoordinateCut
