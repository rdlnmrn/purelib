module

public import Purelib.Curves.Superelliptic.Branches.Caps
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.FanSecant.Cap
import Purelib.Data.Nat.Order

/-! # A shared observation stage for the original native cap annuli -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon.Collar.SeparatedBalancedPreparation (AnnularQuery)

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rat.Fraction.Rational}
  {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}

namespace AnnularSecantBanks

/-- Read the observation stage of the original native annular bank at the given hole. -/
@[expose, inline] public def entryStage (caps : Caps saved fine fineRealized) (floor : Nat)
    (hole : Fin prepared.faces.holes.length)
    (bank : AnnularQuery.FanSecantBank (saved.2.2.get hole).geometry (caps.get hole) floor) : Nat :=
  bank.2.val

end AnnularSecantBanks

/-- The retained annular requests of every actual cap and their common observation stage.

The bounded hole selects the original cap and requested stage floor.
The common stage pays every stored cap request and the supplied floor.
-/
@[expose] public def AnnularSecantBanks (caps : Caps saved fine fineRealized) (floor : Nat) : Type _ :=
  (entries : DependentVector fun hole : Fin prepared.faces.holes.length =>
    AnnularQuery.FanSecantBank (saved.2.2.get hole).geometry (caps.get hole) floor) ×
  {stage : Nat // floor ≤ stage ∧ ∀ hole, AnnularSecantBanks.entryStage caps floor hole (entries.get hole) ≤ stage}

/-- Pay the supplied floor and every retained request with the same maximum. -/
@[inline] private def retainStage {count : Nat} {entry : Fin count → Type u}
    (bank : DependentVector entry) (weight : (index : Fin count) → entry index → Nat) (floor : Nat) :
    (retained : DependentVector entry) ×
      {stage : Nat // floor ≤ stage ∧ ∀ index, weight index (retained.get index) ≤ stage} :=
  let stage := max floor (bank.maximum weight)
  ⟨bank, stage, Nat.Order.le_max_left _ _, fun index =>
    (DependentVector.get_le_maximum weight bank index).trans (Nat.Order.le_max_right _ _)⟩

set_option cleanup.letToHave false in
/-- Prepare the native annular requests of every saved cap and retain their maximum stage. -/
public def prepareAnnularSecantBanks (caps : Caps saved fine fineRealized) (floor : Nat) :
    caps.AnnularSecantBanks floor := by
  let entry (hole : Fin prepared.faces.holes.length) :=
    let geometry := (saved.2.2.get hole).geometry
    let cap := caps.get hole
    AnnularQuery.prepareFanSecantBank geometry cap floor
  let bank := DependentVector.ofFn entry
  exact retainStage bank (AnnularSecantBanks.entryStage caps floor) floor

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
