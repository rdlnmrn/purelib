module

public import Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily
public import Purelib.Data.Vector.Dependent
import Purelib.Data.List.Append
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # Closing an indexed boundary with its exact ordered family of fan disks -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps

open Purelib.Data.List
open Purelib.Data.Vector (DependentVector)
open Purelib.Topology.Mesh (EdgeCancellation)
open Purelib.Topology.Polygon.Stokes (EdgeReordering OrientedEdge Triangulation)
open Purelib.Topology.Surface.Sewing
open Attachment (FamilyPreparation prepareFamily prepareFamily_boundary)

variable {original sourceCount count : Nat}

/-- Retain all supplied ordered disks and their same closed indexed attachment.

The source is the original stored triangulation. Every added block is the
indexed disk on its corresponding signed word, with its own appended
center, and the final attachment has an empty residual boundary.
-/
@[expose] public def DiskClosure (source : Triangulation original sourceCount)
    (word : Fin count → List (OrientedEdge original)) : Type 1 :=
  (disks : DependentVector (fun component => Disk component (word component))) ×
    {family : FamilyPreparation source (Fin.castAdd count) (List.ofFn word) [[]] count
      (fun component => (disks.get component).1) // family.attachment.indexed.triangulation.boundary = []}

/-- Close the supplied original incidence with all supplied retained disks at once.

The declared occurrence reordering accounts for every signed source
edge. The existing family preparation consumes the same disk rows and
uses their original opposite rims, with no residual source word.
-/
public def closeDisks (source : Triangulation original sourceCount) (word : Fin count → List (OrientedEdge original))
    (disks : DependentVector (fun component => Disk component (word component)))
    (ordered : EdgeReordering source.boundary (List.ofFn word).flatten) : DiskClosure source word := by
  let triangles := fun index : Fin count => (disks.get index).1
  let indexed := fun index : Fin count => (disks.get index).2.val
  let empty := fun _ : Unit => ([] : List (OrientedEdge original))
  have ordering : EdgeReordering source.boundary ((List.ofFn word).flatten ++ empty ()) :=
    Eq.mp (congrArg (EdgeReordering source.boundary) (Append.append_nil (List.ofFn word).flatten).symm) ordered
  have opposite (index : Fin count) : EdgeReordering (indexed index).triangulation.boundary
      (((word index).map (VertexSewing.OrientedEdge.map (Fin.castAdd count))).reverse.map OrientedEdge.reverse) :=
    Eq.mpr (congrArg (fun boundary => EdgeReordering boundary _)
      (disks.get index).2.property.1) (EdgeCancellation.EdgeReordering.refl _)
  let family := prepareFamily sourceCount source count count rfl triangles indexed word empty
    ordering opposite List.Pairwise.nil
  have boundaryRead := prepareFamily_boundary sourceCount source count count rfl triangles indexed word empty
    ordering opposite List.Pairwise.nil
  exact ⟨disks, family, boundaryRead⟩

end Purelib.Topology.Surface.Boundary.BoundaryCaps
