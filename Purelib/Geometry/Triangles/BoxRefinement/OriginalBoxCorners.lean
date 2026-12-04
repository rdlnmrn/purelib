module

public import Purelib.Geometry.Triangles.BoxRefinement
import Purelib.Data.List.Membership

/-! # Original box-line cut corner occurrences -/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.List
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- Every original box corner occurs in the actual ordered box-line cut leaves.

The proper box is enclosed by the original triangle through its four closed
corner witnesses. The retained corner search selects an occurrence from the
cuts of that very triangle, using its finite interior sample and the bounds of
the selected face; no preliminary corner insertion is used.
-/
theorem boxLineSequence_corners (box : Box) (proper : box.Proper)
    (triangle : CoordinateTriangle)
    (corners : ∀ i : Fin 4, FaceContains triangle (point (Corners.sideStart box i))) :
    ∀ i : Fin 4, HasVertex (boxLineSequence box triangle).leaves (Corners.sideStart box i) := by
  intro i
  let selected := (boxLineSequence box triangle).locate_corner box proper .original corners i
  have member : selected.val.parent ∈ (boxLineSequence box triangle).leaves :=
    Eq.mpr (congrArg (fun list => selected.val.parent ∈ list) selected.val.split_eq)
      (Membership.mem_append.mpr (.inr (List.Mem.head _)))
  exact ⟨selected.val.parent, member, selected.property.2⟩

end Purelib.Geometry.Triangles.BoxRefinement
