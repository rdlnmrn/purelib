module

import Purelib.Curves.Superelliptic.Infinity.CapFrame
import Purelib.Curves.Superelliptic.Topology.Profile
-- The original fixture bodies reduce the exact dependent owners of the paid closure.
import TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic.Fixture
import TestPurelib.Curves.Superelliptic.Inputs

/-! # Euler characteristic of the original paid quartic frame -/

namespace TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic

open Purelib.Curves.Superelliptic
open Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
open LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
open TestPurelib.Curves.Superelliptic.Inputs (quarticCurve)

/-- The exact quartic branch and infinity defect is ten. -/
private theorem defect : quarticCurve.toCurve.branchProfile.totalDefect = 10 :=
  quarticCurve.toCurve.branchProfile_totalDefect.trans
    (congrArg₂ (fun (degree divisor : Nat) => degree * (3 - 1) + (3 - divisor))
      quarticDegree quarticCurve.ramificationDivisor_eq_one)

/-- The exact paid Riemann–Hurwitz count gives Euler characteristic minus four. -/
private theorem euler :
    let value := (compactClosure (perimeter := perimeter) closed).eulerCharacteristic
    value = 2 * (3 : Int) - (quarticCurve.toCurve.branchProfile.totalDefect : Int) ∧ value = -4 := by
  let value := (compactClosure (perimeter := perimeter) closed).eulerCharacteristic
  have paidEuler : value = 2 * (3 : Int) - (quarticCurve.toCurve.branchProfile.totalDefect : Int) :=
    BoundaryGrid.SourcePayments.compactClosure_eulerCharacteristic_eq_riemannHurwitz
      (perimeter := perimeter) capped.payments sameOwner closed
  exact ⟨paidEuler, paidEuler.trans
    ((congrArg (fun value : Nat => 2 * (3 : Int) - (value : Int)) defect).trans (by decide))⟩

end TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic
