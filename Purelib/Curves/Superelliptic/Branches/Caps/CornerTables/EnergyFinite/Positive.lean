module

import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.Energy.Finite
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.EnergyFinite.Payment
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Strict positivity of the paid ordinary and branch cap assembly -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
namespace LiftedMeshes.VertexPreparation.Collars.Caps.PrimitiveCornerTables

open Purelib.Data.Rat.Fraction.Order.Arithmetic (sub_pos_direct)

/-- A strict budget for the actual cap losses leaves the attached signed sum positive. -/
@[expose] public def PreparedAttachedEnergyPositive : Prop :=
  PreparedAttachedEnergy (fun floor loss signed => loss < floor → 0 < signed)

set_option cleanup.letToHave false in
/-- Paying the actual common-stage cap losses from the ordinary floor leaves positive finite signed energy. -/
public theorem prepared_attached_energy_positive : PreparedAttachedEnergyPositive := by
  intro sheets DegreeShape curve neighborhoods higher original domains prepared realized start requested squareAt
    saved fine
    fineRealized caps coordinates savedPolynomial constants ceiling inverse current ordinaryStart models coefficients
    rows ordinaryStage capStage floor attached ordinary primitives cornerBanks annular sampleStage later support
    envelope ordinaryFloor family ordinaryValues tables capValues capAt physical loss refines strict gap
    ordinaryPaid affordable
  have lower := prepared_attached_energy_lower (floor := floor) (rows := rows) (models := models)
    attached ordinary primitives cornerBanks annular sampleStage later support envelope ordinaryFloor
    refines strict gap ordinaryPaid
  exact (sub_pos_direct affordable).trans_le lower

end LiftedMeshes.VertexPreparation.Collars.Caps.PrimitiveCornerTables
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
