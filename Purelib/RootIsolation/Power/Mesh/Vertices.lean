module

public import Purelib.RootIsolation.Power.Mesh
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Faces
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.RootIsolation.Power.Frame.Move
import Purelib.Topology.Mesh.IndexedQuadrilaterals.Basic
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Data.Fin.Two
import Purelib.Data.List.Deduplicate
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic

/-!
# Original face occurrences of retained mesh vertices

Every retained coordinate is a corner of an actual stored leaf. The exact
inverse of that leaf's cached sheet transports converts a corner label to
its original lower-left sheet and recovers a signed triangle side.
-/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.Topology.Polygon.Stokes

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree}

/-- A cached leaf quadrilateral's two actual faces occur in the original mesh table. -/
private theorem quad_face_occurs (mesh : Mesh budget) (saved : Faces.Leaf mesh.vertices)
    (member : saved ∈ mesh.leaves) (sheet : Fin degree.value) (half : Fin 2) :
    ∃ position : Fin mesh.triangles.length, mesh.triangulation.faces position =
      (mesh.vertices.quadrilateral saved.2.corners sheet).face half := by
  let quad := mesh.vertices.quadrilateral saved.2.corners sheet
  have quadMember : quad ∈ saved.2.quadrilaterals :=
    saved.2.quadrilaterals_eq.symm ▸ OfFn.Basic.mem_ofFn.mpr ⟨sheet, rfl⟩
  let triangle := quad.face half
  have inQuad : triangle ∈ quad.triangles := by
    rcases Fin.Two.finTwo_cases half with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  have faceMember : triangle ∈ saved.2.triangles :=
    Flatten.mem_flatMap.mpr ⟨quad, quadMember, inQuad⟩
  have meshMember : triangle ∈ mesh.triangles :=
    mesh.triangles_eq.symm ▸ Flatten.mem_flatMap.mpr ⟨saved, member, faceMember⟩
  obtain ⟨index, bound, read⟩ := Membership.getElem_of_mem meshMember
  exact ⟨⟨index, bound⟩, (mesh.faces_eq ⟨index, bound⟩).trans read⟩

/-- Every original sheet index over a retained coordinate starts an actual directed triangle side.

The witness keeps an original saved leaf, its corner and the matching
inverse transports in that leaf. Its face is read from the same retained
triangle spine and its side retains the original counterclockwise order.
-/
public theorem point_occurs (mesh : Mesh budget) (point : Gaussian.Basic.Canonical)
    (member : point ∈ mesh.vertices.coordinates) (sheet : Fin degree.value) :
    ∃ (position : Fin mesh.triangles.length) (side : Fin 3),
      ((mesh.triangulation.faces position).edge side).start = mesh.vertices.index point member sheet := by
  have inCorners : point ∈ budget.cornerPoints :=
    (Deduplicate.mem_deduplicateCandidates point _).mp (mesh.vertices.coordinates_eq ▸ member)
  obtain ⟨leaf, source, atCorner⟩ := Flatten.mem_flatMap.mp inCorners
  let boxOf := fun saved : Faces.Leaf mesh.vertices => saved.1.val
  have savedBoxes : mesh.leaves.map boxOf = PreparedBoxPartitions.cells budget.depth cell.box :=
    (congrArg (List.map boxOf) mesh.leaves_eq).trans (mesh.vertices.faces_boxes mesh.atLeastTwo)
  obtain ⟨saved, retained, sameLeaf⟩ := Map.mem_map.mp (savedBoxes.symm ▸ source)
  cases sameLeaf
  let corners := saved.2.corners
  let firstSheet (right : Fin degree.value) := corners.bottom.matching.backward right
  have first_reaches (right : Fin degree.value) : corners.bottom.targetIndex (firstSheet right) = right :=
    (corners.bottom.matching_forward (firstSheet right)).symm.trans (corners.bottom.matching.forward_backward right)
  let diagonalSheet (upper : Fin degree.value) := firstSheet (corners.right.matching.backward upper)
  have diagonal_reaches (upper : Fin degree.value) :
      corners.right.targetIndex (corners.bottom.targetIndex (diagonalSheet upper)) = upper :=
    (congrArg corners.right.targetIndex (first_reaches (corners.right.matching.backward upper))).trans
      ((corners.right.matching_forward _).symm.trans (corners.right.matching.forward_backward upper))
  rcases Membership.mem_cons.mp atCorner with lowerLeft | remaining
  · cases lowerLeft
    obtain ⟨position, exactFace⟩ := quad_face_occurs mesh saved retained sheet 0
    exact ⟨position, 0, congrArg (fun triangle => (triangle.edge 0).start) exactFace⟩
  rcases Membership.mem_cons.mp remaining with lowerRight | remaining
  · cases lowerRight
    obtain ⟨position, exactFace⟩ := quad_face_occurs mesh saved retained (firstSheet sheet) 0
    have side := congrArg (fun triangle => (triangle.edge 1).start) exactFace
    exact ⟨position, 1, side.trans (congrArg (mesh.vertices.index _ member) (first_reaches sheet))⟩
  rcases Membership.mem_cons.mp remaining with upperRight | remaining
  · cases upperRight
    obtain ⟨position, exactFace⟩ := quad_face_occurs mesh saved retained (diagonalSheet sheet) 0
    have side := congrArg (fun triangle => (triangle.edge 2).start) exactFace
    exact ⟨position, 2, side.trans (congrArg (mesh.vertices.index _ member) (diagonal_reaches sheet))⟩
  have upperLeft := Membership.mem_singleton.mp remaining
  cases upperLeft
  let before := corners.top.matching.backward sheet
  have reaches := (congrArg corners.top.targetIndex (diagonal_reaches before)).trans
    ((corners.top.matching_forward before).symm.trans (corners.top.matching.forward_backward sheet))
  obtain ⟨position, exactFace⟩ := quad_face_occurs mesh saved retained (diagonalSheet before) 1
  have side := congrArg (fun triangle => (triangle.edge 2).start) exactFace
  exact ⟨position, 2, side.trans (congrArg (mesh.vertices.index _ member) reaches)⟩

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh
