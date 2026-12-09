module

public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
public import Purelib.Topology.Surface.Sewing.PrimitiveSewing
public import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Fin.Cyclic.Successor

/-! # Exchange the two original signed sources of a contact -/

namespace Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceContact

open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Rat.Fraction (Rational)

variable {vertices count : Nat} {faces : Fin count → OrientedTriangle vertices}

/-- Exchange the two original positive sides while preserving their opposite projections. -/
@[expose] public def swap (contact : SourceContact faces) : SourceContact faces :=
  ⟨contact.right, contact.left, by
    exact ((congrArg OrientedEdge.reverse contact.opposite).trans
      (contact.left.project faces).reverse_reverse).symm⟩

/-- Exchanging the two original sources retains their squared primitive mismatch. -/
public theorem swap_mismatch (contact : SourceContact faces) (values : Fin count → PrimitiveValues 3) :
    contact.swap.mismatch values = contact.mismatch values :=
  congrArg normSq (Purelib.Data.Gaussian.Basic.add_comm
    (contact.right.increment values) (contact.left.increment values))

/-- A mixed prefix/suffix bound for contacts with the prefix first bounds either orientation.

The swapped contact uses the same two original sources. Their positive
corner order and squared mismatch are preserved.
-/
public theorem mismatch_le_of_prefix_first (contact : SourceContact faces)
    (sourceCount : Nat) (values : Fin count → PrimitiveValues 3) (target : Rational)
    (ordered : contact.left.last = cyclicSuccessor (by decide) contact.left.first ∧
      contact.right.last = cyclicSuccessor (by decide) contact.right.first)
    (mixed : (contact.left.source.val < sourceCount ∧ sourceCount ≤ contact.right.source.val) ∨
      (contact.right.source.val < sourceCount ∧ sourceCount ≤ contact.left.source.val))
    (bound : ∀ actual : SourceContact faces,
      actual.left.source.val < sourceCount → sourceCount ≤ actual.right.source.val →
        actual.left.last = cyclicSuccessor (by decide) actual.left.first ∧
          actual.right.last = cyclicSuccessor (by decide) actual.right.first →
        actual.mismatch values ≤ target) : contact.mismatch values ≤ target :=
  mixed.elim (fun sides => bound contact sides.1 sides.2 ordered)
    (fun sides => (contact.swap_mismatch values).symm.trans_le
      (bound contact.swap sides.1 sides.2 ⟨ordered.2, ordered.1⟩))

end Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceContact
