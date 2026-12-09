module

-- The original fixture and cut bodies reduce the exact dependent owner identities checked here.
import TestPurelib.Curves.Superelliptic.Infinity.ClosedQuintic.Fixture
import TestPurelib.Curves.Superelliptic.Infinity.ClosedQuintic.Cut
import TestPurelib.Curves.Superelliptic.Infinity.ClosedQuintic.Cycles
import Purelib.Curves.Superelliptic.Infinity.CapFrame.Genus.Contacts
import Purelib.Curves.Superelliptic.Topology.Profile
import TestPurelib.Curves.Superelliptic.Inputs

/-! # The geometric genus of the retained closed quintic cut -/

namespace TestPurelib.Curves.Superelliptic.Infinity.ClosedQuintic

open Purelib.Curves.Superelliptic
open Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
open TestPurelib.Curves.Superelliptic.Inputs (quinticCurve)

/-- The original three-sheet quintic has four indexed differentials. -/
private theorem quinticDimension : quinticCurve.toCurve.differentialDimension = 4 := by
  calc
    _ = quinticCurve.toCurve.genusCertificate.genus := quinticCurve.toCurve.differentialDimension_eq_genus
    _ = _ := quinticCurve.toCurve.genusCertificate_genus
    _ = ((3 - 1) * (5 - 1) - (1 - 1)) / 2 :=
      congrArg₂ (fun (degree divisor : Nat) => ((3 - 1) * (degree - 1) - (divisor - 1)) / 2)
        quinticDegree quinticCurve.ramificationDivisor_eq_one
    _ = 4 := by decide

/-- The actual retained quintic cut has four handles from its original normalized pivots. -/
private theorem closed_quintic_genus_four : selectedCycles.2.1.2.pivots.length = 4 :=
  (BoundaryGrid.SourcePayments.closedCutCycles_handles_eq_differentialDimension closed capped.payments sameOwner
    fineCoordinates fineInternal fineContacts closedCut.2 selectedCycles).trans quinticDimension

end TestPurelib.Curves.Superelliptic.Infinity.ClosedQuintic
