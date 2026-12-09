module

public import Purelib.Topology.Surface.DiskClosure.Primitive
public import Purelib.Topology.Surface.DiskClosure.Extend.Contacts
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveRefinement
import Purelib.Topology.Surface.DiskClosure.DirectedSides
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.Order
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.Totals
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.List.Attach
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Field
import Purelib.Topology.Polygon.Stokes

/-! # Geometric rates on the original contact word of a retained disk closure -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Topology.Polygon.Stokes (OrientedEdge Triangulation EdgeReordering triangleEdgeOccurrences)
open Purelib.Topology.Surface.Cut.Patch (CutPatch)
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open SewnPrimitiveContacts (SourceContact ContactBank sourceContacts_cyclic)
open SewnPrimitiveRefinement (ContactRate ContactRates)

variable {original sourceCount count : Nat} {source : Triangulation original sourceCount}
  {word : Fin count → List (OrientedEdge original)}
  {closed : DiskClosure source word}
  {indices : List (Fin closed.2.val.attachment.triangles.length)}
  {boundary : List (OrientedEdge (original + count))}
  {patch : CutPatch closed.2.val.attachment.indexed.triangulation.faces indices boundary}
  {assembly : CutPatch.Assembly closed.2.val.attachment.indexed.triangulation.faces patch}

/-- Build the rates in the exact original closed contact order.

Each finite contact is read through its original two finite sources.
Both appended sides cancel in the same retained disk rim bank. Each
mixed contact keeps its own local allowance and both original side
occurrences, independent of their order.
-/
public def prepareContactRates (closed : DiskClosure source word)
    {indices : List (Fin closed.2.val.attachment.triangles.length)}
    {boundary : List (OrientedEdge (original + count))}
    {patch : CutPatch closed.2.val.attachment.indexed.triangulation.faces indices boundary}
    {assembly : CutPatch.Assembly closed.2.val.attachment.indexed.triangulation.faces patch}
    (bank : ContactBank assembly)
    (frame : EdgeReordering source.boundary (List.ofFn word).flatten)
    (noReversed : ∀ edge ∈ source.boundary, edge.reverse ∉ triangleEdgeOccurrences source.faces)
    (ordered : ∀ (row : Fin count) (index : Fin (word row).length), ((word row).get index).finish =
      ((word row).get (cyclicSuccessor ((Nat.zero_le index.val).trans_lt index.isLt) index)).start)
    (unique : ∀ row, Function.Injective (fun index : Fin (word row).length => ((word row).get index).start))
    (rim : Nat → (row : Fin count) → Data.Vector Canonical (word row).length)
    (finiteValues : Nat → Fin sourceCount → PrimitiveValues 3)
    (diskValues : Nat → (row : Fin count) → Fin (closed.1.get row).1.length → PrimitiveValues 3)
    (read : ∀ stage row face, diskValues stage row face = Disk.cornerValues (closed.1.get row) (rim stage row) face)
    (finite : Rational) (finiteNonnegative : 0 ≤ finite)
    (mixed : SourceContact closed.2.val.attachment.indexed.triangulation.faces → Rational)
    (mixedNonnegative : ∀ contact ∈ bank.entries, 0 ≤ mixed contact)
    (finitePaid : ∀ contact ∈ bank.entries,
      ∀ (left : contact.left.source.val < sourceCount) (right : contact.right.source.val < sourceCount) stage,
        (closed.finiteContactPreimage contact left right).mismatch (finiteValues stage) ≤ quarterRadius finite stage)
    (mixedPaid : ∀ contact ∈ bank.entries,
      (contact.left.source.val < sourceCount ∧ sourceCount ≤ contact.right.source.val) ∨
        (contact.right.source.val < sourceCount ∧ sourceCount ≤ contact.left.source.val) →
      ∀ stage, contact.mismatch (closed.2.val.cornerValues (finiteValues stage) (diskValues stage)) ≤
        quarterRadius (mixed contact) stage) :
    ContactRates bank (fun stage => closed.2.val.cornerValues (finiteValues stage) (diskValues stage)) := by
  let values := fun stage => closed.2.val.cornerValues (finiteValues stage) (diskValues stage)
  let make (entry : {c // c ∈ bank.entries}) :
      ContactRate closed.2.val.attachment.indexed.triangulation.faces values := by
    let contact := entry.val
    let scale := contact.prefixAllowance sourceCount finite mixed
    have nonnegative := contact.prefixAllowance_nonnegative sourceCount finite mixed
      finiteNonnegative (mixedNonnegative contact entry.property)
    have cyclic := sourceContacts_cyclic assembly contact (bank.entries_eq ▸ entry.property)
    refine ⟨contact, scale, nonnegative, ?_⟩
    intro stage
    have finiteBound (left : contact.left.source.val < sourceCount) (right : contact.right.source.val < sourceCount) :
        contact.mismatch (values stage) ≤ quarterRadius finite stage :=
      (closed.finiteContactPreimage_mismatch contact left right (finiteValues stage) (diskValues stage)).trans_le
        (finitePaid contact entry.property left right stage)
    have diskZero (left : sourceCount ≤ contact.left.source.val) (right : sourceCount ≤ contact.right.source.val) :
        contact.mismatch (values stage) = 0 :=
      closed.appendedContact_mismatch_zero ordered unique (rim stage) (finiteValues stage) (diskValues stage)
        (read stage) contact left right (closed.appendedContact_same_disk frame noReversed contact left right cyclic)
    exact (contact.mismatch_le_prefixAllowance (values stage) sourceCount (quarterRadius finite stage)
      (fun contact => quarterRadius (mixed contact) stage) finiteBound diskZero
      (fun order => mixedPaid contact entry.property order stage)).trans_eq
        (contact.prefixAllowance_map sourceCount finite mixed (fun scale => quarterRadius scale stage)
          (Rat.Fraction.Field.zero_div_direct _))
  let entries := bank.entries.attach.map make
  have cover : entries.map ContactRate.contact = bank.entries :=
    (Data.List.Map.map_map ContactRate.contact make bank.entries.attach).trans
      (Data.List.attach_map_subtype_val bank.entries)
  exact ContactRates.build entries cover

end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure
