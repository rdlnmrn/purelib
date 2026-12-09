module

public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceSides
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.List.Membership

/-! # Native corner order of the contacts enumerated by a sewn cut -/

namespace Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts

open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.List
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle)
open Purelib.Topology.Surface.Cut.Patch (CutPatch)
open Purelib.Topology.Surface.Cut

variable {vertexCount faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}

/-- Every contact in the actual assembly enumeration reads two positively ordered native sides.

The occurrence order and its original signed seam are kept by
`sourceContacts`. The statement uses the cached native corner indices.
-/
public theorem sourceContacts_cyclic {indices : List (Fin faceCount)}
    {boundary : List (OrientedEdge vertexCount)} {patch : CutPatch faces indices boundary}
    (assembly : CutPatch.Assembly faces patch) (contact : SourceContact faces)
    (member : contact ∈ sourceContacts assembly) :
    contact.left.last = cyclicSuccessor (by decide) contact.left.first ∧
      contact.right.last = cyclicSuccessor (by decide) contact.right.first := by
  induction assembly with
  | triangle => exact (List.not_mem_nil member).elim
  | sew left right firstBase secondBase opposite seam leftOrdered rightOrdered =>
    change contact ∈ SourceContact.ofSeam seam opposite :: (sourceContacts left ++ sourceContacts right) at member
    rcases Membership.mem_cons.mp member with same | member
    · exact same.symm ▸ SourceContact.ofSeam_cyclic seam opposite
    · rcases Membership.mem_append.mp member with member | member
      · exact leftOrdered member
      · exact rightOrdered member

end Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
