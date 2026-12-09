module

public import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.Totals
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveAccounting

/-! # Sewing charges and face errors from one retained contact total -/

namespace Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.CachedSample

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Topology.Polygon.Stokes (OrientedTriangle)

variable {vertices count : Nat} {faces : Fin count → OrientedTriangle vertices}
  {patch : SewingTree.SewnPatch faces} {values : Fin count → PrimitiveSewing.PrimitiveValues 3}

/-- A bound on the total mismatch pays the local contact accuracy of the cached readings.

Each source contact appears in the retained bank, so the same nonnegative total
bounds the mismatch on every contact used by the sewing tree.
-/
public theorem localAccuracy_of_contactTotal (sample : CachedSample patch values)
    (bank : SewnPrimitiveContacts.ContactBank patch.assembly) {allowance : Rational}
    (paid : bank.totalMismatch values ≤ allowance) :
    SewnPrimitiveRequests.LocalAccuracy allowance sample.sewn.readings :=
  SewnPrimitiveContacts.localAccuracy_of_sourceContacts sample.sewn.readings
    (fun contact member =>
      (bank.mismatch_le_totalMismatch values contact (bank.entries_eq.symm ▸ member)).trans paid)

/-- A bound on the contact total pays the retained sample's actual sewing charges.

Each contact is bounded by the total. The existing reading-tree estimate
then pays the charges including the inherited corrections.
-/
public theorem totalCharge_le_of_contactTotal (sample : CachedSample patch values)
    (bank : SewnPrimitiveContacts.ContactBank patch.assembly) {allowance : Rational}
    (paid : bank.totalMismatch values ≤ allowance) :
    SewnPrimitiveAccounting.totalCharge sample.sewn.readings ≤
      ((SewnPrimitiveAccounting.shape patch.assembly).factor : Rational) * allowance :=
  SewnPrimitiveRequests.totalCharge_le (sample.localAccuracy_of_contactTotal bank paid)

/-- A paid contact total bounds the actual cached face errors by the assembly request's target. -/
public theorem accurate_of_contactTotal (sample : CachedSample patch values)
    (bank : SewnPrimitiveContacts.ContactBank patch.assembly) {target : Rational}
    (request : SewnPrimitiveRequests.Request patch.assembly target)
    (paid : bank.totalMismatch values ≤ request.tolerance) :
    sample.faces.squaredErrors < target :=
  sample.faces_eq.symm ▸ bank.accurate request sample.sewn.readings
    (fun contact member => (bank.mismatch_le_totalMismatch values contact member).trans paid)

end Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.CachedSample
