module

import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.EnergyReserve.BranchSum
public import Purelib.Curves.Superelliptic.Branches.Caps
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Cut.Reserve

/-! # Closed-surface reserve for the original native cap rows -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement

namespace LiftedMeshes.VertexPreparation.Collars.Caps

open Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation (closedEnergyReserve branchEnergyReserve)
open Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation (branchEnergyReserve_sum_lt)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}

/-- The native reserves indexed by the original cap rows use strictly less than the closed cap allowance.

The row lookup uses the actual saved hole order. The existing branch bijection pays each original branch once.
-/
public theorem reserved_rows_sum_lt_closedEnergyReserve (caps : Caps saved fine fineRealized)
    {ordinaryFloor : Rational} (positive : 0 < ordinaryFloor) :
    let holeReserve (hole : Fin prepared.faces.holes.length) :=
      branchEnergyReserve ordinaryFloor curve.polynomial.natDegree
        (prepared.faces.holes[hole.val]'hole.isLt).index
    sumFin (fun row : Fin caps.counts.count => holeReserve (Fin.cast caps.counts.count_eq row)) <
      closedEnergyReserve ordinaryFloor := by
  intro holeReserve
  let requests := branchEnergyReserve ordinaryFloor curve.polynomial.natDegree
  exact (caps.reserved_rows_sum_eq requests).trans_lt (branchEnergyReserve_sum_lt positive _)

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
