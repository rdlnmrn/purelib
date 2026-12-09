module

public import Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk.CornerValues
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Fin.Cyclic.Successor

/-! # Exact matching of both primitive increments inside one retained disk -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk

open Purelib.Data
open Fin.Cyclic.Successor (cyclicSuccessor)
open Gaussian.Basic (Canonical)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact SourceEdge)

variable {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}

/-- Opposite sides in one actual disk have exactly cancelling primitive increments.

Both sides read the same retained bank at their two shared vertices.
The original cyclic endpoint law and rim start uniqueness identify
those positions without selecting any new sample.
-/
public theorem contact_mismatch_zero (disk : Disk component word)
    (ordered : ∀ index : Fin word.length, (word.get index).finish =
      (word.get (cyclicSuccessor ((Nat.zero_le index.val).trans_lt index.isLt) index)).start)
    (unique : Function.Injective (fun index : Fin word.length => (word.get index).start))
    (rim : Data.Vector Canonical word.length)
    (contact : SourceContact disk.2.val.triangulation.faces) :
    contact.mismatch (disk.cornerValues rim) = 0 := by
  let values := disk.cornerValues rim
  have start := disk.cornerValues_eq_of_vertex ordered unique rim (congrArg OrientedEdge.start contact.opposite)
  have finish := disk.cornerValues_eq_of_vertex ordered unique rim (congrArg OrientedEdge.finish contact.opposite)
  have reverse : contact.right.increment values = contact.left.reverse.increment values :=
    congrArg₂ (· - ·) finish start
  unfold SourceContact.mismatch
  rw [reverse, SourceEdge.increment_reverse, Gaussian.Basic.add_comm, Gaussian.Basic.Canonical.neg_add_cancel,
      Gaussian.Norm.Basic.normSq_zero]

end Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk
