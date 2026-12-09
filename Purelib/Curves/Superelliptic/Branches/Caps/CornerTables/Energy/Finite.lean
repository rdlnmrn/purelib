module

public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.EnergyFinite.Payment
import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.Energy.Cap

/-! # Signed energy of the paid ordinary and branch cap assembly -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
namespace LiftedMeshes.VertexPreparation.Collars.Caps.PrimitiveCornerTables

open Purelib.Data
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation (cornerEnergy)

set_option cleanup.letToHave false in
/-- The exact shared observation stage pays native caps from the signed ordinary floor.

The stored branch primitives and corner banks give the actual cap row
energies. The signed sum reads those same values through the attachment.
-/
public theorem prepared_attached_energy_lower : PreparedAttachedEnergyLower := by
  intro sheets DegreeShape curve neighborhoods higher original domains prepared realized start requested squareAt
    saved fine
    fineRealized caps coordinates savedPolynomial constants ceiling inverse current ordinaryStart models coefficients
    rows ordinaryStage capStage floor attached ordinary primitives cornerBanks annular sampleStage later support
    envelope ordinaryFloor family ordinaryValues tables capValues capAt physical loss refines strict gap ordinaryPaid
  have capPaid (row : Fin caps.counts.count) : -loss row ≤ sumFin (fun face => cornerEnergy (capValues row face)) :=
    prepare_cap_energy_lower_on_support primitives cornerBanks annular sampleStage later row
      (refines row) (strict row) (gap row)
  exact family.cornerEnergy_lower_of_row_losses ordinaryValues capValues ordinaryFloor loss ordinaryPaid capPaid

end LiftedMeshes.VertexPreparation.Collars.Caps.PrimitiveCornerTables
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
