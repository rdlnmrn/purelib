module

-- The original fixture and cut bodies reduce the exact dependent owner identities checked here.
import TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic.Fixture
import TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic.Cut
import TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic.Cycles
import Purelib.Curves.Superelliptic.Infinity.CapFrame.Genus.Contacts
import Purelib.Curves.Superelliptic.Topology.Profile
import TestPurelib.Curves.Superelliptic.Inputs

/-! # The geometric genus of the retained closed quartic cut -/

namespace TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic

open Purelib.Curves.Superelliptic
open Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
open TestPurelib.Curves.Superelliptic.Inputs (quarticCurve)

/-- The original three-sheet quartic has three indexed differentials. -/
private theorem quarticDimension : quarticCurve.toCurve.differentialDimension = 3 := by
  calc
    _ = quarticCurve.toCurve.genusCertificate.genus := quarticCurve.toCurve.differentialDimension_eq_genus
    _ = _ := quarticCurve.toCurve.genusCertificate_genus
    _ = ((3 - 1) * (4 - 1) - (1 - 1)) / 2 :=
      congrArg₂ (fun (degree divisor : Nat) => ((3 - 1) * (degree - 1) - (divisor - 1)) / 2)
        quarticDegree quarticCurve.ramificationDivisor_eq_one
    _ = 3 := by decide

/-- The actual retained quartic cut has three handles from its original normalized pivots. -/
private theorem closed_quartic_genus_three : selectedCycles.2.1.2.pivots.length = 3 :=
  (BoundaryGrid.SourcePayments.closedCutCycles_handles_eq_differentialDimension closed capped.payments sameOwner
    fineCoordinates fineInternal fineContacts closedCut.2 selectedCycles).trans quarticDimension

end TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic
