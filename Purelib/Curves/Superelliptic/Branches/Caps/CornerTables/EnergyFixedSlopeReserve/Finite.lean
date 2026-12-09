module

public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.EnergyFixedSlope.Reserve
import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.EnergyReserve.Finite
import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.CutRelative.BranchReserve
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Cut.Reserve
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Signed energy of the original fixed-slope finite attachment -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic (sub_lt_sub_left_direct)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation (cornerEnergy)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Framed (FixedSlopeFrame)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps.ParameterPath.Polygon

namespace LiftedMeshes.VertexPreparation.Collars.Caps

open Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation (closedEnergyReserve branchEnergyReserve)
open PrimitiveCornerTables (attached_energy_lower_of_paid_rows)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {frame : FixedSlopeFrame original}
  {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {coefficients : GaussianVector curve.differentialDimension}

set_option cleanup.letToHave false in
/-- The literal fixed-slope cap table pays its original allocated branch reserves.

The packed table supplies every signed cap-row sum. The branch count
and original hole enumeration bound the sum of the same row reserves.
-/
public theorem FixedSlopeTables.branch_reserves_paid {caps : Caps saved fine fineRealized}
    {rows : curve.RowPolynomials coefficients} {sampleStage depth floor : Nat}
    (tables : FixedSlopeTables frame caps rows sampleStage depth)
    (annular : caps.AnnularSecantBanks floor) (later : annular.stage ≤ sampleStage)
    (ordinaryFloor : Fraction.Rational) (positive : 0 < ordinaryFloor)
    (envelope : Fin prepared.faces.holes.length → Box)
    (radius : ∀ hole : Fin prepared.faces.holes.length,
      let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
      (saved.2.2.get hole).overlaps.cap.radius * 2 ≤ (frame.get branch).support.cap.radius)
    (refines : ∀ hole : Fin prepared.faces.holes.length,
      let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
      (frame.get branch).support.cap.box.Refines (envelope hole))
    (covered : ∀ hole : Fin prepared.faces.holes.length,
      let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
      tables.boundaryLoss hole (envelope hole) ≤ branchEnergyReserve ordinaryFloor curve.polynomial.natDegree branch) :
    let loss := fun row : Fin caps.counts.count =>
      branchEnergyReserve ordinaryFloor curve.polynomial.natDegree
        (prepared.faces.holes[(Fin.cast caps.counts.count_eq row).val]'(Fin.cast caps.counts.count_eq row).isLt).index
    tables.primitiveTables.RowsPaid loss ∧ sumFin loss < closedEnergyReserve ordinaryFloor := by
  intro loss
  let reserve (hole : Fin prepared.faces.holes.length) :=
    branchEnergyReserve ordinaryFloor curve.polynomial.natDegree
      (prepared.faces.holes[hole.val]'hole.isLt).index
  exact ⟨tables.rows_paid_of_boundary_loss annular later envelope reserve radius refines covered,
    caps.reserved_rows_sum_lt_closedEnergyReserve positive⟩

set_option cleanup.letToHave false in
/-- The signed finite surface retains more than the ordinary floor less the allocated closed cap reserve.

Each original branch allocation bounds the boundary charge of the same
saved fixed-slope row. The ordinary prefix and packed native cap rows are
read from the actual attachment, preserving the three signed corner values.
-/
public theorem FixedSlopeTables.attached_energy_lower_of_branch_reserves {caps : Caps saved fine fineRealized}
    {rows : curve.RowPolynomials coefficients} {sampleStage depth floor : Nat}
    (tables : FixedSlopeTables frame caps rows sampleStage depth)
    (annular : caps.AnnularSecantBanks floor) (later : annular.stage ≤ sampleStage)
    (attached : AttachmentPreparation fineRealized caps)
    (ordinary : Fin attached.assembly.count → PrimitiveValues 3)
    (ordinaryFloor : Fraction.Rational) (positive : 0 < ordinaryFloor)
    (ordinaryPaid : ordinaryFloor ≤ sumFin (fun face => cornerEnergy (ordinary face)))
    (envelope : Fin prepared.faces.holes.length → Box)
    (radius : ∀ hole : Fin prepared.faces.holes.length,
      let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
      (saved.2.2.get hole).overlaps.cap.radius * 2 ≤ (frame.get branch).support.cap.radius)
    (refines : ∀ hole : Fin prepared.faces.holes.length,
      let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
      (frame.get branch).support.cap.box.Refines (envelope hole))
    (covered : ∀ hole : Fin prepared.faces.holes.length,
      let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
      tables.boundaryLoss hole (envelope hole) ≤ branchEnergyReserve ordinaryFloor curve.polynomial.natDegree branch) :
    let family := attached.family
    let capValues := fun row face => tables.primitiveTables.get row face
    ordinaryFloor - closedEnergyReserve ordinaryFloor <
      sumFin (fun face => cornerEnergy (family.cornerValues ordinary capValues face)) := by
  intro family capValues
  have paid := tables.branch_reserves_paid annular later ordinaryFloor positive envelope radius refines covered
  have finite := attached_energy_lower_of_paid_rows attached ordinary tables.primitiveTables _ paid.1
    ordinaryFloor ordinaryPaid
  exact (sub_lt_sub_left_direct paid.2 ordinaryFloor).trans_le finite

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
