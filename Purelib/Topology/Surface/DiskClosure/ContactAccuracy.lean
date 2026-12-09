module

public import Purelib.Topology.Surface.DiskClosure.Extend.Contacts
public import Purelib.Topology.Surface.DiskClosure.Primitive
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.Totals
public import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.DiskClosure.DirectedSides

/-! # Original finite and disk source payments for a closed contact -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

open Purelib.Data
open Fin.Cyclic.Successor (cyclicSuccessor)
open Gaussian.Basic (Canonical)
open Rat.Fraction (Rational)
open Purelib.Topology.Polygon.Stokes (OrientedEdge Triangulation EdgeReordering triangleEdgeOccurrences)
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open SewnPrimitiveContacts (SourceContact)

variable {original sourceCount count : Nat} {source : Triangulation original sourceCount}
  {word : Fin count → List (OrientedEdge original)}

set_option cleanup.letToHave false in
/-- A closed contact pays from its actual finite or mixed comparison, or cancels on the same disk.

The original contact fixes both ordered positive sides. A finite pair is
decoded in the original attachment. If both sides are appended, the
frame rule forces one disk and its single rim table gives exact cancellation.
-/
public theorem contact_mismatch_le (closed : DiskClosure source word)
    (frame : EdgeReordering source.boundary (List.ofFn word).flatten)
    (noReversed : ∀ edge ∈ source.boundary, edge.reverse ∉ triangleEdgeOccurrences source.faces)
    (ordered : ∀ (row : Fin count) (index : Fin (word row).length), ((word row).get index).finish =
      ((word row).get (cyclicSuccessor ((Nat.zero_le index.val).trans_lt index.isLt) index)).start)
    (unique : ∀ row, Function.Injective (fun index : Fin (word row).length => ((word row).get index).start))
    (rim : (row : Fin count) → Data.Vector Canonical (word row).length)
    (finiteValues : Fin sourceCount → PrimitiveValues 3)
    (diskValues : (row : Fin count) → Fin (closed.1.get row).1.length → PrimitiveValues 3)
    (read : ∀ row face, diskValues row face = Disk.cornerValues (closed.1.get row) (rim row) face)
    (contact : SourceContact closed.2.val.attachment.indexed.triangulation.faces)
    (cyclic : contact.left.last = cyclicSuccessor (by decide) contact.left.first ∧
      contact.right.last = cyclicSuccessor (by decide) contact.right.first)
    {allowance : Rational} (nonnegative : 0 ≤ allowance)
    (finitePaid : ∀ (left : contact.left.source.val < sourceCount) (right : contact.right.source.val < sourceCount),
      (closed.finiteContactPreimage contact left right).mismatch finiteValues ≤ allowance)
    (mixedPaid : (contact.left.source.val < sourceCount ∧ sourceCount ≤ contact.right.source.val) ∨
        (contact.right.source.val < sourceCount ∧ sourceCount ≤ contact.left.source.val) →
      contact.mismatch (closed.2.val.cornerValues finiteValues diskValues) ≤ allowance) :
    contact.mismatch (closed.2.val.cornerValues finiteValues diskValues) ≤ allowance := by
  let values := closed.2.val.cornerValues finiteValues diskValues
  have finiteBound (left : contact.left.source.val < sourceCount) (right : contact.right.source.val < sourceCount) :
      contact.mismatch values ≤ allowance :=
    (closed.finiteContactPreimage_mismatch contact left right finiteValues diskValues).trans_le
      (finitePaid left right)
  have suffix (left : sourceCount ≤ contact.left.source.val) (right : sourceCount ≤ contact.right.source.val) :
      contact.mismatch values = 0 :=
    closed.appendedContact_mismatch_zero ordered unique rim finiteValues diskValues read contact left right
      (closed.appendedContact_same_disk frame noReversed contact left right cyclic)
  exact (contact.mismatch_le_prefixAllowance values sourceCount allowance (fun _ => allowance)
    finiteBound suffix mixedPaid).trans
      (contact.prefixAllowance_le sourceCount allowance (fun _ => allowance) nonnegative (le_refl _) (le_refl _))

end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure
