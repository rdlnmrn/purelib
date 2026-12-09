module

public import Purelib.Topology.Surface.DiskClosure.ContactAccuracy
public import Purelib.Topology.Surface.Boundary.BoundaryContactSources

/-! # Pay the original exposed source pairs of a closed cut -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

open Purelib.Data
open Fin.Cyclic.Successor (cyclicSuccessor)
open Gaussian.Basic (Canonical)
open Rat.Fraction (Rational)
open Purelib.Topology.Polygon.Stokes (OrientedEdge Triangulation EdgeReordering triangleEdgeOccurrences)
open Purelib.Topology.Surface.Cut.Patch (CutPatch)
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Boundary.BoundaryContactSources (BoundaryContactBank)
open Purelib.Topology.Surface.Word.ProjectedEdgePairs (ProjectedEdgePairing)

variable {original sourceCount count : Nat} {source : Triangulation original sourceCount}
  {word : Fin count → List (OrientedEdge original)}

set_option cleanup.letToHave false in
/-- The cached original exposed pairs pay from the finite or mixed allowances of their exact source faces.

The bank is the original dependent bank of the displayed cut and pairing.
Each retained pair keeps its two positive ordered corners; the disk-only
case cancels on that same ordered pair and native disk table.
-/
public theorem exposed_mismatches_le (closed : DiskClosure source word)
    {indices : List (Fin closed.2.val.attachment.triangles.length)}
    {boundary : List (OrientedEdge (original + count))}
    (patch : CutPatch closed.2.val.attachment.indexed.triangulation.faces indices boundary)
    (pairing : ProjectedEdgePairing patch.vertexLabels patch.boundary)
    (bank : BoundaryContactBank patch pairing) (originalBank : bank = BoundaryContactBank.build patch pairing)
    (frame : EdgeReordering source.boundary (List.ofFn word).flatten)
    (noReversed : ∀ edge ∈ source.boundary, edge.reverse ∉ triangleEdgeOccurrences source.faces)
    (ordered : ∀ (row : Fin count) (index : Fin (word row).length), ((word row).get index).finish =
      ((word row).get (cyclicSuccessor ((Nat.zero_le index.val).trans_lt index.isLt) index)).start)
    (unique : ∀ row, Function.Injective (fun index : Fin (word row).length => ((word row).get index).start))
    (rim : (row : Fin count) → Data.Vector Canonical (word row).length)
    (finiteValues : Fin sourceCount → PrimitiveValues 3)
    (diskValues : (row : Fin count) → Fin (closed.1.get row).1.length → PrimitiveValues 3)
    (read : ∀ row face, diskValues row face = Disk.cornerValues (closed.1.get row) (rim row) face)
    {allowance : Rational} (nonnegative : 0 ≤ allowance)
    (finitePaid : ∀ (index : Fin pairing.pairs.length),
      let contact := (bank.entries.get index).contact
      ∀ (left : contact.left.source.val < sourceCount) (right : contact.right.source.val < sourceCount),
        (closed.finiteContactPreimage contact left right).mismatch finiteValues ≤ allowance)
    (mixedPaid : ∀ (index : Fin pairing.pairs.length),
      let contact := (bank.entries.get index).contact
      (contact.left.source.val < sourceCount ∧ sourceCount ≤ contact.right.source.val) ∨
        (contact.right.source.val < sourceCount ∧ sourceCount ≤ contact.left.source.val) →
      contact.mismatch (closed.2.val.cornerValues finiteValues diskValues) ≤ allowance) :
    ∀ index, (bank.entries.get index).contact.mismatch (closed.2.val.cornerValues finiteValues diskValues) ≤
      allowance := by
  intro index
  let contact := (bank.entries.get index).contact
  let cyclic (value : BoundaryContactBank patch pairing) :=
    let actual := (value.entries.get index).contact
    actual.left.last = cyclicSuccessor (by decide) actual.left.first ∧
      actual.right.last = cyclicSuccessor (by decide) actual.right.first
  have cornerOrder : cyclic bank := (congrArg cyclic originalBank).mpr
    (BoundaryContactBank.build_cyclic patch pairing index)
  exact closed.contact_mismatch_le frame noReversed ordered unique rim finiteValues diskValues read contact
    cornerOrder nonnegative (finitePaid index) (mixedPaid index)

end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure
