module

public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceSides
public import Purelib.Topology.Surface.Sewing.PrimitiveSewing
public import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Fin.Cyclic.Successor

/-! # Compare contacts by a shared original triangle-side source -/

namespace Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceContact

open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)

/-- Matching an original directed source in either orientation fixes the same squared mismatch.

Both contacts retain positive ordered corners. Directed occurrence
uniqueness identifies their opposite sources as well as the shared source.
-/
public theorem mismatch_eq_of_shared_source {vertices count : Nat} {native : Fin count → OrientedTriangle vertices}
    (actual paid : SourceContact native)
    (actualLeft : actual.left.last = cyclicSuccessor (by decide) actual.left.first)
    (actualRight : actual.right.last = cyclicSuccessor (by decide) actual.right.first)
    (paidLeft : paid.left.last = cyclicSuccessor (by decide) paid.left.first)
    (paidRight : paid.right.last = cyclicSuccessor (by decide) paid.right.first)
    (unique : ∀ left right leftSide rightSide,
      (native left).edge leftSide = (native right).edge rightSide → left = right ∧ leftSide = rightSide)
    (values : Fin count → PrimitiveValues 3) (source : SourceEdge count)
    (fromActual : actual.left = source ∨ actual.right = source)
    (fromPaid : paid.left = source ∨ paid.right = source) :
    actual.mismatch values = paid.mismatch values := by
  have reversed (contact : SourceContact native) :
      (contact.right.project native).reverse = contact.left.project native :=
    (congrArg OrientedEdge.reverse contact.opposite).trans
      (contact.left.project native).reverse_reverse
  apply actual.mismatch_eq_of_projected_side paid actualLeft actualRight paidLeft paidRight unique values
  cases fromActual with
  | inl first =>
    cases fromPaid with
    | inl last => exact .inl (congrArg (fun side => side.project native) (first.trans last.symm))
    | inr last => exact .inr (congrArg (fun side => side.project native) (first.trans last.symm))
  | inr first =>
    let read (side : SourceEdge count) := (side.project native).reverse
    cases fromPaid with
    | inl last =>
      exact .inr ((reversed actual).symm.trans ((congrArg read (first.trans last.symm)).trans paid.opposite.symm))
    | inr last =>
      exact .inl ((reversed actual).symm.trans ((congrArg read (first.trans last.symm)).trans (reversed paid)))

end Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceContact
