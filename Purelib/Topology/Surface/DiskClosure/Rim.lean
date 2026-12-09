module

public import Purelib.Topology.Surface.DiskClosure.Dual
import Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk.Faces
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # The original opposite rim side in a retained disk closure -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing

variable {original sourceCount count : Nat} {source : Triangulation original sourceCount}
  {word : Fin count → List (OrientedEdge original)}

/-- Read the exact closed face of the disk at an original rim coordinate. -/
public abbrev rimFace (closed : DiskClosure source word)
    (component : Fin count) (index : Fin (word component).length) :
    Fin closed.2.val.attachment.triangles.length :=
  closed.diskIndex component (Fin.cast (closed.1.get component).word_length.symm index)

/-- Side one of that retained disk face is the reverse of the same closed rim edge.

The original bounded rim index selects the saved disk face. The original
vertex inclusion sends its rim endpoints into the actual closed mesh.
-/
public theorem rimFace_side (closed : DiskClosure source word)
    (component : Fin count) (index : Fin (word component).length) :
    (closed.2.val.attachment.indexed.triangulation.faces (closed.rimFace component index)).edge 1 =
      (VertexSewing.OrientedEdge.map (Fin.castAdd count) ((word component).get index)).reverse := by
  let disk := closed.1.get component
  let face := Fin.cast disk.word_length.symm index
  let read (position : Fin (word component).length) :=
    (VertexSewing.OrientedEdge.map (Fin.castAdd count) ((word component).get position)).reverse
  have restored : Fin.cast disk.word_length face = index := Fin.ext rfl
  have onDisk := (disk.rim_side face).trans (congrArg read restored)
  exact (congrArg (fun triangle => triangle.edge 1) (closed.disk_face component face)).trans onDisk

end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure
